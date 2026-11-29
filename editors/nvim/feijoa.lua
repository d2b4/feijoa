-- Feijoa (.fj) Neovim LSP 3.17 configuration for `feijoa lsp` + `:FeijoaGoals`.
-- Works on Neovim 0.10+ (`vim.lsp.start` with per-workspace root detection and client reuse).
--
-- Usage in init.lua:
--   require("feijoa").setup({
--     -- bin = "/path/to/feijoa", -- optional; auto-detects .lake/build/bin/feijoa or PATH
--     -- roots = { "lib" },       -- optional; passed as repeatable --root flags
--     -- fuel = 1024,             -- optional; passed as --fuel
--   })

local M = {}

local function find_root_dir(fname)
  local markers = { "lakefile.lean", "lakefile.toml", ".git" }
  if vim.fs and vim.fs.root then
    return vim.fs.root(fname, markers) or vim.fs.dirname(fname)
  end
  local found = vim.fs.find(markers, { path = fname, upward = true })[1]
  return found and vim.fs.dirname(found) or vim.fn.fnamemodify(fname, ":h")
end

local function build_cmd(opts, root_dir)
  if opts.cmd then
    return opts.cmd
  end
  local bin = opts.bin
  if not bin or bin == "" then
    local local_bin = root_dir .. "/.lake/build/bin/feijoa"
    if vim.fn.executable(local_bin) == 1 then
      bin = local_bin
    else
      bin = "feijoa"
    end
  end
  local cmd = { bin, "lsp" }
  for _, r in ipairs(opts.roots or { "lib" }) do
    local p = (r:sub(1, 1) == "/") and r or (root_dir .. "/" .. r)
    if vim.fn.isdirectory(p) == 1 then
      table.insert(cmd, "--root")
      table.insert(cmd, p)
    end
  end
  if opts.fuel and opts.fuel > 0 then
    table.insert(cmd, "--fuel")
    table.insert(cmd, tostring(math.floor(opts.fuel)))
  end
  return cmd
end

local function format_goals(result)
  local goals = (result and result.goals) or {}
  if #goals == 0 then
    return { "No open goals." }
  end
  local lines = {}
  for idx, g in ipairs(goals) do
    if idx > 1 then
      table.insert(lines, "")
    end
    local label = g.hole and ("?" .. g.hole) or "?_"
    local sp = g.span and (tostring(g.span.line) .. ":" .. tostring(g.span.col)) or "?:?"
    table.insert(lines, string.format("%s:%s: goal %s [%s]", g.module or "?", sp, label, g.declaration or "?"))
    if g.dims and #g.dims > 0 then
      table.insert(lines, "  dims: " .. table.concat(g.dims, ", "))
    end
    if g.faces and #g.faces > 0 then
      table.insert(lines, "  faces: " .. table.concat(g.faces, ", "))
    end
    if g.locals then
      for _, loc in ipairs(g.locals) do
        table.insert(lines, string.format("  %s : %s", loc.name or "_", loc.type or "?"))
      end
    end
    table.insert(lines, "  |- " .. (g.target or "?"))
  end
  return lines
end

function M.show_goals(bufnr)
  bufnr = bufnr or vim.api.nvim_get_current_buf()
  local clients = vim.lsp.get_clients({ bufnr = bufnr, name = "feijoa" })
  local client = clients[1]
  if not client then
    vim.notify("Feijoa LSP is not attached to this buffer.", vim.log.levels.WARN)
    return
  end
  local pos = vim.api.nvim_win_get_cursor(0)
  local params = {
    textDocument = vim.lsp.util.make_text_document_params(bufnr),
    position = { line = pos[1] - 1, character = pos[2] },
  }
  client:request("feijoa/goals", params, function(err, result)
    if err then
      vim.notify("feijoa/goals error: " .. tostring(err.message or err), vim.log.levels.ERROR)
      return
    end
    local lines = format_goals(result)
    vim.cmd("botright 10new")
    local gbuf = vim.api.nvim_get_current_buf()
    vim.bo[gbuf].buftype = "nofile"
    vim.bo[gbuf].bufhidden = "wipe"
    vim.bo[gbuf].swapfile = false
    vim.bo[gbuf].filetype = "feijoa-goals"
    vim.api.nvim_buf_set_lines(gbuf, 0, -1, false, lines)
    vim.bo[gbuf].modifiable = false
  end, bufnr)
end

function M.setup(opts)
  opts = opts or {}

  vim.filetype.add({
    extension = { fj = "feijoa" },
  })

  vim.api.nvim_create_user_command("FeijoaGoals", function()
    M.show_goals()
  end, { desc = "Show open Feijoa cubical proof goals via feijoa/goals" })

  vim.api.nvim_create_autocmd("FileType", {
    group = vim.api.nvim_create_augroup("FeijoaLsp", { clear = true }),
    pattern = "feijoa",
    callback = function(args)
      local root_dir = find_root_dir(args.file)
      vim.lsp.start({
        name = "feijoa",
        cmd = build_cmd(opts, root_dir),
        root_dir = root_dir,
      })
    end,
  })
end

return M
