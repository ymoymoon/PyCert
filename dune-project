(lang dune 3.21)
(using rocq 0.11)

(name rocq-pycert)

(generate_opam_files true)

(license MIT)
(authors "Yoshihiro Imai")
(maintainers "Yoshihiro Imai")
(source
 (github proof-ninja/PyCert))

(package
 (name rocq-pycert)
 (synopsis "Formalization of a Python subset: syntax and semantics")
 (depends
  (rocq-core (>= 9.0))
  (rocq-stdlib (>= 9.0))))
