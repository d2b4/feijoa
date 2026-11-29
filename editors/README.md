# Feijoa Editor Clients (`feijoa lsp`)

Lightweight, zero-dependency editor integrations for Feijoa's built-in LSP 3.17 server (`feijoa lsp`), supporting live diagnostics, hover types, go-to-definition, completion, document symbols, and the custom `feijoa/goals` request for inspecting open cubical proof goals.

Both clients sit **outside the soundness TCB**; batch verification still runs `feijoa check` / `bash scripts/verify.sh`.

## Prerequisites

Build the `feijoa` binary once from the repository root:

```sh
lake build feijoa
```

The binary lives at `.lake/build/bin/feijoa` (or install it onto your `PATH`).

---

## Visual Studio Code (`editors/vscode/`)

`editors/vscode/` is a self-contained zero-dependency VS Code extension (syntax highlighting + direct stdio LSP client, no `npm install` required).

### Install (symlink into your VS Code extensions directory)

```sh
ln -s "$(pwd)/editors/vscode" "$HOME/.vscode/extensions/feijoa"
```

Restart VS Code (or run **Developer: Reload Window**), then open any `.fj` file.

### Settings

| Setting | Default | Purpose |
| --- | --- | --- |
| `feijoa.serverPath` | `""` | Path to the `feijoa` executable. If empty, auto-discovers `<workspace>/.lake/build/bin/feijoa` and falls back to `feijoa` on `PATH`. |
| `feijoa.roots` | `["lib"]` | Module root directories passed as repeatable `--root DIR` flags (relative paths resolve against the workspace folder; missing directories are skipped). |
| `feijoa.fuel` | `1024` | Kernel/elaborator `--fuel` passed to `feijoa lsp`. |

### Commands

- **Feijoa: Show Open Goals** (`feijoa.showGoals`) — queries `feijoa/goals` for the active `.fj` file and prints each open `(Ψ, Φ, Γ ⊢ target)` goal to the `Feijoa Goals` output channel.
- **Feijoa: Restart Language Server** (`feijoa.restartServer`) — cleanly shuts down and respawns `feijoa lsp`.

---

## Neovim (`editors/nvim/feijoa.lua`)

`editors/nvim/feijoa.lua` works on Neovim `0.10+` (`vim.lsp.start` with automatic per-workspace root detection and client reuse).

### Install

Copy or symlink `editors/nvim/feijoa.lua` into your Neovim config (e.g., `~/.config/nvim/lua/feijoa.lua`) and call `setup` from `init.lua`:

```lua
require("feijoa").setup({
  -- Optional overrides:
  -- bin = "/path/to/feijoa",
  -- roots = { "lib" },
  -- fuel = 1024,
})
```

### Commands

- `:FeijoaGoals` — sends `feijoa/goals` for the current `.fj` buffer and opens a scratch split showing every open cubical proof goal with its `(Ψ, Φ, Γ)` context.
