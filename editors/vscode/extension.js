'use strict';

const cp = require('child_process');
const fs = require('fs');
const path = require('path');
const vscode = require('vscode');

class FeijoaLspClient {
  constructor(output, diagnostics) {
    this.output = output;
    this.diagnostics = diagnostics;
    this.proc = null;
    this.buf = Buffer.alloc(0);
    this.nextId = 1;
    this.pending = new Map();
    this.ready = false;
  }

  resolveServerCmd() {
    const cfg = vscode.workspace.getConfiguration('feijoa');
    const folders = vscode.workspace.workspaceFolders || [];
    const wsRoot = folders.length > 0 ? folders[0].uri.fsPath : process.cwd();

    let serverPath = (cfg.get('serverPath') || '').trim();
    if (!serverPath) {
      const localBin = path.join(wsRoot, '.lake', 'build', 'bin', 'feijoa');
      serverPath = fs.existsSync(localBin) ? localBin : 'feijoa';
    }

    const args = ['lsp'];
    const roots = cfg.get('roots') || ['lib'];
    for (const r of roots) {
      const resolved = path.isAbsolute(r) ? r : path.join(wsRoot, r);
      if (fs.existsSync(resolved)) {
        args.push('--root', resolved);
      }
    }
    const fuel = cfg.get('fuel');
    if (typeof fuel === 'number' && fuel > 0) {
      args.push('--fuel', String(Math.floor(fuel)));
    }
    return { serverPath, args, wsRoot };
  }

  async start() {
    if (this.proc) {
      return;
    }
    const { serverPath, args, wsRoot } = this.resolveServerCmd();
    this.output.appendLine(`[feijoa] starting: ${serverPath} ${args.join(' ')}`);

    this.proc = cp.spawn(serverPath, args, {
      cwd: wsRoot,
      stdio: ['pipe', 'pipe', 'pipe'],
    });
    this.buf = Buffer.alloc(0);

    this.proc.stdout.on('data', (chunk) => this.onData(chunk));
    this.proc.stderr.on('data', (chunk) => {
      this.output.append(`[feijoa stderr] ${chunk.toString('utf8')}`);
    });
    this.proc.on('exit', (code, signal) => {
      this.output.appendLine(`[feijoa] exited (code=${code}, signal=${signal})`);
      this.ready = false;
      for (const { reject } of this.pending.values()) {
        reject(new Error('feijoa lsp exited'));
      }
      this.pending.clear();
      this.proc = null;
    });
    this.proc.on('error', (err) => {
      this.output.appendLine(`[feijoa] spawn error: ${err.message}`);
      vscode.window.showErrorMessage(`Feijoa LSP failed to start (${serverPath}): ${err.message}`);
    });

    const rootUri = vscode.Uri.file(wsRoot).toString();
    await this.request('initialize', {
      processId: process.pid,
      rootUri,
      capabilities: {},
    });
    this.notify('initialized', {});
    this.ready = true;

    for (const doc of vscode.workspace.textDocuments) {
      if (doc.languageId === 'feijoa') {
        this.didOpen(doc);
      }
    }
  }

  async stop() {
    if (!this.proc) {
      return;
    }
    const p = this.proc;
    this.ready = false;
    try {
      await Promise.race([
        this.request('shutdown', null),
        new Promise((resolve) => setTimeout(resolve, 1000)),
      ]);
      this.notify('exit', null);
    } catch (_) {
      // Ignore errors while shutting down.
    }
    setTimeout(() => {
      if (p.exitCode === null) {
        p.kill();
      }
    }, 500);
    this.proc = null;
  }

  sendRaw(msg) {
    if (!this.proc || !this.proc.stdin.writable) {
      return;
    }
    const body = Buffer.from(JSON.stringify(msg), 'utf8');
    const header = Buffer.from(`Content-Length: ${body.length}\r\n\r\n`, 'ascii');
    this.proc.stdin.write(Buffer.concat([header, body]));
  }

  request(method, params) {
    return new Promise((resolve, reject) => {
      if (!this.proc) {
        reject(new Error('feijoa lsp is not running'));
        return;
      }
      const id = this.nextId++;
      this.pending.set(id, { resolve, reject });
      this.sendRaw({ jsonrpc: '2.0', id, method, params });
    });
  }

  notify(method, params) {
    this.sendRaw({ jsonrpc: '2.0', method, params });
  }

  didOpen(doc) {
    if (!this.ready) return;
    this.notify('textDocument/didOpen', {
      textDocument: {
        uri: doc.uri.toString(),
        languageId: 'feijoa',
        version: doc.version,
        text: doc.getText(),
      },
    });
  }

  didChange(doc) {
    if (!this.ready) return;
    this.notify('textDocument/didChange', {
      textDocument: { uri: doc.uri.toString(), version: doc.version },
      contentChanges: [{ text: doc.getText() }],
    });
  }

  didClose(doc) {
    if (!this.ready) return;
    this.notify('textDocument/didClose', {
      textDocument: { uri: doc.uri.toString() },
    });
    this.diagnostics.delete(doc.uri);
  }

  onData(chunk) {
    this.buf = Buffer.concat([this.buf, chunk]);
    while (true) {
      const sep = this.buf.indexOf('\r\n\r\n');
      if (sep === -1) return;
      const headerText = this.buf.slice(0, sep).toString('ascii');
      const match = /Content-Length:\s*(\d+)/i.exec(headerText);
      if (!match) {
        this.output.appendLine(`[feijoa] malformed LSP header (stopping server): ${headerText}`);
        this.buf = Buffer.alloc(0);
        this.stop();
        return;
      }
      const len = parseInt(match[1], 10);
      const total = sep + 4 + len;
      if (this.buf.length < total) return;
      const payload = this.buf.slice(sep + 4, total).toString('utf8');
      this.buf = this.buf.slice(total);
      let msg;
      try {
        msg = JSON.parse(payload);
      } catch (err) {
        this.output.appendLine(`[feijoa] invalid JSON from server: ${err.message}`);
        continue;
      }
      this.handleMessage(msg);
    }
  }

  handleMessage(msg) {
    if (msg.id !== undefined && this.pending.has(msg.id)) {
      const { resolve, reject } = this.pending.get(msg.id);
      this.pending.delete(msg.id);
      if (msg.error) {
        reject(new Error(msg.error.message || 'LSP error'));
      } else {
        resolve(msg.result);
      }
      return;
    }
    if (msg.method === 'textDocument/publishDiagnostics' && msg.params) {
      const uri = vscode.Uri.parse(msg.params.uri);
      const items = (msg.params.diagnostics || []).map((d) => {
        const range = toVsRange(d.range);
        const sev = toVsSeverity(d.severity);
        const diag = new vscode.Diagnostic(range, d.message || '', sev);
        if (d.code !== undefined) diag.code = d.code;
        if (d.source) diag.source = d.source;
        return diag;
      });
      this.diagnostics.set(uri, items);
    }
  }
}

function toVsRange(r) {
  if (!r || !r.start || !r.end) {
    return new vscode.Range(0, 0, 0, 1);
  }
  return new vscode.Range(
    new vscode.Position(r.start.line || 0, r.start.character || 0),
    new vscode.Position(r.end.line || 0, r.end.character || 0)
  );
}

function toVsSeverity(sev) {
  switch (sev) {
    case 1: return vscode.DiagnosticSeverity.Error;
    case 2: return vscode.DiagnosticSeverity.Warning;
    case 3: return vscode.DiagnosticSeverity.Information;
    case 4: return vscode.DiagnosticSeverity.Hint;
    default: return vscode.DiagnosticSeverity.Error;
  }
}

function formatGoals(res) {
  const goals = (res && Array.isArray(res.goals)) ? res.goals : [];
  if (goals.length === 0) {
    return 'No open goals.';
  }
  return goals.map((g) => {
    const label = g.hole ? `?${g.hole}` : '?_';
    const sp = g.span ? `${g.span.line}:${g.span.col}` : '?:?';
    const lines = [`${g.module}:${sp}: goal ${label} [${g.declaration}]`];
    if (Array.isArray(g.dims) && g.dims.length > 0) {
      lines.push(`  dims: ${g.dims.join(', ')}`);
    }
    if (Array.isArray(g.faces) && g.faces.length > 0) {
      lines.push(`  faces: ${g.faces.join(', ')}`);
    }
    if (Array.isArray(g.locals)) {
      for (const loc of g.locals) {
        lines.push(`  ${loc.name} : ${loc.type}`);
      }
    }
    lines.push(`  |- ${g.target}`);
    return lines.join('\n');
  }).join('\n\n');
}

let client = null;

async function activate(context) {
  const output = vscode.window.createOutputChannel('Feijoa');
  const goalsOutput = vscode.window.createOutputChannel('Feijoa Goals');
  const diagnostics = vscode.languages.createDiagnosticCollection('feijoa');
  client = new FeijoaLspClient(output, diagnostics);

  context.subscriptions.push(output, goalsOutput, diagnostics);

  try {
    await client.start();
  } catch (err) {
    output.appendLine(`[feijoa] initial start failed: ${err.message}`);
  }

  context.subscriptions.push(
    vscode.workspace.onDidOpenTextDocument((doc) => {
      if (doc.languageId === 'feijoa') client.didOpen(doc);
    }),
    vscode.workspace.onDidChangeTextDocument((e) => {
      if (e.document.languageId === 'feijoa') client.didChange(e.document);
    }),
    vscode.workspace.onDidCloseTextDocument((doc) => {
      if (doc.languageId === 'feijoa') client.didClose(doc);
    })
  );

  const selector = { language: 'feijoa', scheme: 'file' };

  context.subscriptions.push(
    vscode.languages.registerHoverProvider(selector, {
      async provideHover(doc, pos) {
        if (!client || !client.ready) return null;
        const res = await client.request('textDocument/hover', {
          textDocument: { uri: doc.uri.toString() },
          position: { line: pos.line, character: pos.character },
        });
        if (!res || !res.contents) return null;
        const value = typeof res.contents === 'string' ? res.contents : (res.contents.value || '');
        if (!value) return null;
        return new vscode.Hover(new vscode.MarkdownString(value), res.range ? toVsRange(res.range) : undefined);
      },
    }),
    vscode.languages.registerDefinitionProvider(selector, {
      async provideDefinition(doc, pos) {
        if (!client || !client.ready) return null;
        const res = await client.request('textDocument/definition', {
          textDocument: { uri: doc.uri.toString() },
          position: { line: pos.line, character: pos.character },
        });
        if (!res) return null;
        const locs = Array.isArray(res) ? res : [res];
        return locs.filter((l) => l && l.uri).map((l) => new vscode.Location(vscode.Uri.parse(l.uri), toVsRange(l.range)));
      },
    }),
    vscode.languages.registerCompletionItemProvider(selector, {
      async provideCompletionItems(doc, pos) {
        if (!client || !client.ready) return [];
        const res = await client.request('textDocument/completion', {
          textDocument: { uri: doc.uri.toString() },
          position: { line: pos.line, character: pos.character },
        });
        const items = Array.isArray(res) ? res : (res && Array.isArray(res.items) ? res.items : []);
        return items.map((it) => {
          const ci = new vscode.CompletionItem(it.label, it.kind ? it.kind - 1 : vscode.CompletionItemKind.Text);
          if (it.detail) ci.detail = it.detail;
          return ci;
        });
      },
    }, '.'),
    vscode.languages.registerDocumentSymbolProvider(selector, {
      async provideDocumentSymbols(doc) {
        if (!client || !client.ready) return [];
        const res = await client.request('textDocument/documentSymbol', {
          textDocument: { uri: doc.uri.toString() },
        });
        if (!Array.isArray(res)) return [];
        return res.map((s) => new vscode.DocumentSymbol(
          s.name,
          s.detail || '',
          s.kind ? s.kind - 1 : vscode.SymbolKind.Function,
          toVsRange(s.range),
          toVsRange(s.selectionRange || s.range)
        ));
      },
    }),
    vscode.commands.registerCommand('feijoa.showGoals', async () => {
      const editor = vscode.window.activeTextEditor;
      if (!editor || editor.document.languageId !== 'feijoa') {
        vscode.window.showInformationMessage('Open a .fj file to inspect Feijoa goals.');
        return;
      }
      if (!client || !client.ready) {
        vscode.window.showWarningMessage('Feijoa LSP is not running.');
        return;
      }
      const pos = editor.selection.active;
      const res = await client.request('feijoa/goals', {
        textDocument: { uri: editor.document.uri.toString() },
        position: { line: pos.line, character: pos.character },
      });
      goalsOutput.clear();
      goalsOutput.appendLine(formatGoals(res));
      goalsOutput.show(true);
    }),
    vscode.commands.registerCommand('feijoa.restartServer', async () => {
      if (client) {
        await client.stop();
        await client.start();
      }
    })
  );
}

async function deactivate() {
  if (client) {
    await client.stop();
  }
}

module.exports = { activate, deactivate };
