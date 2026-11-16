# PyCert

A Rocq formalization of a subset of Python: syntax and semantics. It is the Python-side
foundation of [`rocq-python-plugin`](../rocq-python-plugin).

## Status

Early work in progress. Syntax and semantics are defined; **nothing is proved about the
semantics yet**.

## The subset

Each AST node corresponds to one Python construct.

| AST (`Python.v`)                  | Python                                |
|-----------------------------------|---------------------------------------|
| `PyName x` / `PyNone` / `PyInt n` | `x` / `None` / integer literal        |
| `PyCon tag [a1; ...; an]`         | `("tag", a1, ..., an)`                |
| `PyField e i` (`i >= 1`)          | `e[i]`                                |
| `PyCall f a`                      | `f(a)`                                |
| `PyAssign x e`                    | `x = e`                               |
| `PyDefs [PyDef f x body; ...]`    | consecutive `def f(x): ...`           |
| `PyIfCon e tag t f`               | `if e[0] == "tag": t` / `else: f`     |
| `PyReturn e` / `PyRaise msg`      | `return e` / `raise Exception("msg")` |

No `lambda` (closures are hoisted into `def`), one argument per function and call, data as
tagged tuples, and consecutive `def`s form a recursive group.

## Semantics

Big-step, call-by-value, left-to-right (`PythonSem.v`). Environments are immutable
association lists; a `def` group is a recursive closure group. Errors come only from `raise`;
ill-typed operations such as `e[0]` on an integer have no rule (stuck).

This is a simplified model of Python's scoping. It agrees with Python only if no variable is
assigned twice on one execution path and every variable is defined before use. These
conditions are not yet formalized. Divergence and Python's recursion limit are not modeled.

## Layout

```
theories/Common.v      global names, result type
theories/Python.v      syntax
theories/PythonSem.v   semantics
```

## Building

Requires Rocq >= 9.0 (tested with 9.0.1) and dune >= 3.21.

```sh
dune build
dune install   # optional: provides the theory `PyCert` to other projects
```

`rocq-pycert.opam` is generated from `dune-project`.

## Related

[`rocq-python-plugin`](../rocq-python-plugin) depends on PyCert. It contains the MiniML
formalization, the MiniML-to-Python translation (and the statement of its correctness), and
the extraction plugin.
