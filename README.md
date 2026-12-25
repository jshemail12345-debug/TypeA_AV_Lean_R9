# Type A Associated Varieties — Lean 4 R9

[![Lean build and kernel audit](https://github.com/jshemail12345-debug/TypeA_AV_Lean_R9/actions/workflows/lean-ci.yml/badge.svg)](https://github.com/jshemail12345-debug/TypeA_AV_Lean_R9/actions/workflows/lean-ci.yml)

Lean 4 formalization and kernel-audit project accompanying the manuscript:

**Associated Varieties of Simple Affine Vertex Algebras in Type A at All Levels**

This repository contains the Lean 4.19.0 / Mathlib v4.19.0 source project, the manuscript source, and the R9 coverage, source-map, and audit records.

> **Scope.** The R9 record reports that the manuscript's main internal proof chain and the key Appendix constructions have been checked in Lean's kernel, with explicit external VOA, representation-theoretic, analytic, and algebraic-geometric source interfaces. This is not a claim that every cited theorem or the underlying VOA and algebraic-geometry theories have been rebuilt from first principles in Lean. See [`reports/R9_COVERAGE_CN.md`](reports/R9_COVERAGE_CN.md) and [`reports/R9_SOURCE_MAP_CN.md`](reports/R9_SOURCE_MAP_CN.md) for the exact boundary.

## Repository layout

- `AVCheck/` — Lean modules for the formalization (148 source modules).
- `AVCheck.lean` — aggregate project entry point, importing `AVCheck.CertificateR9`.
- `Audit.lean` — named-declaration axiom audit.
- `AuditEnvironment.lean` — environment-wide audit of safe project constants.
- `AuditMain.lean` / `CheckMain.lean` — audit and print the eight final theorem signatures.
- `TypeA_AV.tex` — LaTeX source of the manuscript (at the repository root).
- `reports/` — R9 coverage, source map, verification instructions, and saved audit/build logs.
- `lakefile.toml`, `lean-toolchain` — pinned project configuration.

## Toolchain

- Lean: `leanprover/lean4:v4.19.0`
- Mathlib: `v4.19.0` (pinned in `lakefile.toml`)

## Reproduce the checks locally

With Lean 4.19.0 and Lake installed, run these commands from the repository root:

```bash
lake update
lake exe cache get
lake build
lake env lean -s 131072 -t 0 Audit.lean
lake env lean -s 131072 -t 0 AuditEnvironment.lean
lake env lean -s 131072 -t 0 AuditMain.lean
lake env lean -s 131072 -t 0 CheckMain.lean
```

The first setup/build steps require network access to fetch the pinned dependencies and Mathlib cache. The saved outputs from the R9 run are in `reports/`; they are records of that run, not a substitute for reproducing it in a fresh environment.

## Automated GitHub Actions checks

The `Lean build and kernel audit` workflow runs on pushes to `main`, pull requests targeting `main`, and manual dispatch. It builds the `AVCheck` library and then runs all four audit/check entry points listed above. The four command outputs are uploaded as a workflow artifact named `lean-r9-audit-logs` so that the results can be reviewed for each run.

A green workflow means the checked-in project builds and the configured Lean audit commands complete successfully on the GitHub runner. It does not remove or discharge the external source interfaces described in the R9 coverage and source-map reports.

## R9 reported results

According to the included R9 reports and logs:

- 148 Lean project modules;
- 5,318 named declarations included in the cumulative audit;
- 9,308 safe project constants included in the environment audit;
- 8 final theorem declarations audited;
- no `sorry` and no custom axioms reported;
- the reported axioms are Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.

These figures are quoted from the included verification records. Consult the source-map document for all retained source interfaces and theorem premises.

## Manuscript and contact information

The manuscript source contains author, affiliation, and contact details. This repository is public; review these fields before distributing further copies. No separate software license is included; all rights remain reserved unless a license is added.
