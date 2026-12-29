# The Core Language

Core is the fully explicit language that Feijoa's elaborator produces and its kernel checks ([terminology](../terminology.md#surface-language-and-core-language)). `feijoa check --emit-core` prints it, so that a reader can see exactly what was checked. Feijoa does not read it back, and no theorem ties the printed text to the grammar below ([ADR-27](../decisions/adr-27-no-core-text-format-no-disk-cache.md)). Its syntax may change without notice ([compatibility policy](compatibility.md)).

This document has the grammar of that text and the steps from a source file to the kernel. Authors write the [surface language](surface-grammar.md) instead. The [rule sheet](rule-sheet.md) says what each form means, and almost every form below is one form there.

## Grammar

In core, every argument is written out, every binder has its type, and every eliminator has its motive. The printer is `Feijoa/Frontend/Surface/PrettyCore.lean`. It prints parentheses around everything that is not an `Atom`, so application is always between two atoms: `(add m) n`.

```ebnf
Module      ::= "module" ModName Import* Decl*
Import      ::= "import" ModName
ModName     ::= Ident ("." Ident)*

Decl        ::= "def"     Ident LevelParams? ":" Expr ":=" Expr        (* unfolds *)
              | "opaque"  Ident LevelParams? ":" Expr ":=" Expr        (* does not unfold *)
              | "theorem" Ident LevelParams? ":" Expr ":=" Expr        (* does not unfold *)
              | "axiom"   Ident LevelParams? ":" Expr

LevelParams ::= ".{" Ident ("," Ident)* "}"
LevelInst   ::= ".{" Lvl ("," Lvl)* "}"
Lvl         ::= "succ" LvlAtom | "max" LvlAtom LvlAtom | LvlAtom
LvlAtom     ::= NatLit | Ident | "(" Lvl ")"

Dim         ::= "0" | "1" | Ident
Cof         ::= Dim "=" Dim | "(" Cof "\\/" Cof ")" | "(" Cof "/\\" Cof ")" | "(" "forall" Ident "." Cof ")"

Expr        ::= Atom | Atom Atom | Atom "@" Dim
              | "fun" "(" Ident ":" Expr ")" "=>" Expr | "<" Ident ">" Expr

              (* types *)
              | "Pi" "(" Ident ":" Expr ")" "->" Expr | "Sigma" "(" Ident ":" Expr ")" "*" Expr
              | "PathP" "(" Ident "." Expr ")" Atom Atom | "Id" Atom Atom Atom
              | "Sum" Atom Atom | "List" Atom | "Susp" Atom | "Trunc" Atom
              | "Quot" Atom "(" Ident Ident "." Expr ")" | "Pushout" Atom Atom Atom Atom Atom
              | "Glue" "[" Cof "->" "(" Expr "," Expr ")" "]" Atom
              | "U" LvlAtom | "El" Atom

              (* codes: elements of a universe U *)
              | "cEmpty" LvlAtom | "cUnit" LvlAtom | "cBool" LvlAtom | "cNat" LvlAtom | "cS1" LvlAtom
              | "cU" LvlAtom LvlAtom | "lift" Atom
              | "cPi" "(" Ident ":" Expr ")" "->" Expr | "cSigma" "(" Ident ":" Expr ")" "*" Expr
              | "cPathP" "(" Ident "." Expr ")" Atom Atom | "cId" Atom Atom Atom
              | "cSum" Atom Atom | "cList" Atom | "cSusp" Atom | "cTrunc" Atom
              | "cQuot" Atom "(" Ident Ident "." Expr ")" | "cPushout" Atom Atom Atom Atom Atom
              | "cGlue" "[" Cof "->" "(" Expr "," Expr ")" "]" Atom

              (* constructors and projections *)
              | "fst" Atom | "snd" Atom | "succ" Atom | "inl" Atom | "inr" Atom | "cons" Atom Atom
              | "loop" Dim | "merid" Atom Dim | "inTrunc" Atom | "squash" Atom Atom Dim
              | "idIn" "[" Cof "]" Atom
              | "quotIn" Atom | "quotEq" Atom Atom Atom Dim | "quotTrunc" Atom Atom Atom Atom Dim Dim
              | "inlP" Atom | "inrP" Atom | "glueP" Atom Atom Atom Dim
              | "glue" "[" Cof "->" "(" Expr "," Expr "," Expr ")" "]" Atom Atom
              | "unglue" "[" Cof "->" Expr "]" Atom Atom

              (* eliminators: the motive first, the eliminated term last, except in boolRec *)
              | "emptyRec" "(" Ident "." Expr ")" Atom
              | "boolRec" "(" Ident "." Expr ")" Atom Atom Atom
              | "natRec" "(" Ident "." Expr ")" Atom "(" Ident Ident "." Expr ")" Atom
              | "sumRec" "(" Ident "." Expr ")" "(" Ident "." Expr ")" "(" Ident "." Expr ")" Atom
              | "listRec" "(" Ident "." Expr ")" Atom "(" Ident Ident Ident "." Expr ")" Atom
              | "s1Rec" "(" Ident "." Expr ")" Atom "(" Ident "." Expr ")" Atom
              | "suspRec" "(" Ident "." Expr ")" Atom Atom "(" Ident Ident "." Expr ")" Atom
              | "truncRec" "(" Ident "." Expr ")" "(" Ident "." Expr ")" Atom Atom
              | "idRec" "(" Ident Ident "." Expr ")" Atom Atom Atom Atom
              | "quotRec" "(" Ident "." Expr ")" "(" Ident "." Expr ")" Atom Atom Atom
              | "pushoutRec" "(" Ident "." Expr ")" "(" Ident "." Expr ")" "(" Ident "." Expr ")" "(" Ident Ident "." Expr ")" Atom

              (* partial elements, composition and coercion *)
              | "split" "[" Cof "->" Expr "|" Cof "->" Expr "]"
              | "com" "(" Ident "." Expr ")" Dim Dim "[" Cof "->" Ident "." Expr "]" Atom
              | "hcom" Atom Dim Dim "[" Cof "->" Ident "." Expr "]" Atom
              | "fhcom" Atom Dim Dim "[" Cof "->" Ident "." Expr "]" Atom
              | "coe" "(" Ident "." Expr ")" Dim Dim Atom
              | "coeSusp" "(" Ident "." Expr ")" Dim Dim Atom
              | "coeTrunc" "(" Ident "." Expr ")" Dim Dim Atom
              | "coeId" "(" Ident "." Expr "," Expr "," Expr ")" Dim Dim Atom
              | "coeQuot" "(" Ident "." Expr "," "(" Ident Ident "." Expr ")" ")" Dim Dim Atom
              | "coePushout" "(" Ident "." Expr "," Expr "," Expr "," Expr "," Expr ")" Dim Dim Atom

Atom        ::= "Empty" | "Unit" | "Bool" | "Nat" | "S1"
              | "tt" | "true" | "false" | "zero" | "nil" | "base" | "north" | "south" | "abort"
              | NatLit
              | ModName LevelInst?                                     (* a variable, or a declaration *)
              | "(" Expr "," Expr ")" | "(" Expr ":" Expr ")" | "(" Expr ")"
```

For example, `feijoa check --emit-core examples/NatAdd.fj` starts like this:

```text
module Examples.NatAdd

def add : Pi (m : Nat) -> Pi (n : Nat) -> Nat :=
  fun (m : Nat) => fun (n : Nat) => natRec (_. Nat) n (k rec. succ rec) m

theorem add_zero_left : Pi (n : Nat) -> PathP (_. Nat) ((add zero) n) n :=
  fun (n : Nat) => <i> n
```

## From source to the kernel

1. **Parse.** The surface parser reads the file and gives each declaration its line and column. It expands structures and sections.
2. **Order the imports.** Starting from the root file, the loader finds every imported module. A cycle or a missing module is an error.
3. **Elaborate, then compare with the source.** The elaborator fills in what the author left out, which gives a core module. The validator compares that module with the source ([elaborator.md](elaborator.md)).
4. **Resolve names.** Each name in the core module becomes a number: the position of a binder, or the place of a declaration in the signature. An unqualified name that two imports declare is an error unless it is written as `Mod.name`.
5. **Check.** The kernel's `checkDecl` checks each declaration in order. The result keeps each declaration of the source next to its kernel term, which the theorem about checked files needs ([correctness.md](correctness.md)).

Every failure is reported as a `Diagnostic` with the stage that failed. The [compatibility policy](compatibility.md#44-diagnostics---json-on-stderr) has its fields and stages, and the [guide](../guide.md) explains the codes that authors meet.
