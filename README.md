# PyCert

A Rocq formalization of a subset of Python: syntax and semantics. It is the Python-side
foundation of [`rocq-python-plugin`](../rocq-python-plugin).

## Status

Early work in progress. Syntax and semantics are defined; **nothing is proved about the
semantics yet**.

## The subset

Each constructor is named after the node of Python's `ast` module (`Name`, `Tuple`,
`Subscript`, `Compare`, `IfExp`, `Call`, `Lambda`), except `PyRaise` and `PyLetRec`, which have
no single `ast` node (see below).

Expressions (`pyexpr`):

| AST (`Python.v`)                          | Python (`ast` node)                                     |
|-------------------------------------------|---------------------------------------------------------|
| `PyName x`                                | `x` (`Name`)                                            |
| `PyNone` / `PyInt n` / `PyStr s`          | `None` / integer / string literal (`Constant`)          |
| `PyTuple [e1; ...; en]`                   | `(e1, ..., en)` (`Tuple`)                               |
| `PySubscript e idx`                       | `e[idx]` (`Subscript`)                                  |
| `PyCompare l PyEq r`                      | `l == r` (`Compare`, one comparison)                    |
| `PyCall f a`                              | `f(a)` (`Call`, one argument)                           |
| `PyLambda x body`                         | `(lambda x: body)` (`Lambda`, one parameter)            |
| `PyIfExp test body orelse`                | `(body if test else orelse)` (`IfExp`)                  |
| `PyName PyRuntimeRaise` (called as `PyCall`) | `raise_(m)`, a helper defined at the top of the output (`raise` is a statement, not an expression) |
| `PyLetRec [PyDef f x body; ...] i`        | `(lambda: ((f := lambda x: body), ...)[i])()` (several nodes: `Call`, `Lambda`, `Subscript`, `Tuple`, `NamedExpr`) |

Statements (`pystmt`, top level only): `PyAssign x e` is `x = e`, and `PyDefs [PyDef f x body; ...]`
is a group of mutually recursive global functions, `f = lambda x: body`.

Everything that computes a value is an **expression**. A `let` is `(lambda x: body)(value)`.
There is one argument per function and call, and data are tagged tuples.

## Semantics

Big-step, call-by-value, left-to-right (`PythonSem.v`). Environments are immutable
association lists; a `lambda` captures the environment where it is created, and a group of
recursive functions (`PyLetRec`, `PyDefs`) is a recursive closure group. Errors come only from
`PyRaise`; ill-typed operations such as `e[0]` on an integer have no rule (stuck).

This is a simplified model of Python's scoping. It agrees with Python only if every variable is
defined before use, and an inner binding of a name is never used to refer to an outer variable
of the same name (the translation in rocq-python-plugin names variables by nesting depth, so
the same name is rebound only in inner scopes). A group of recursive functions (`PyLetRec`) is
printed inside an immediately called lambda, so its names stay local. These conditions are not
yet formalized. Divergence and Python's recursion limit are not modeled.

Python limits the nesting depth of one expression (about 200 levels, measured on 3.9, 3.14 and
3.15), so a very deeply nested expression cannot be compiled.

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
