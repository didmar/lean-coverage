# lean-coverage

<!-- Replace YOUR_USERNAME and YOUR_GIST_ID with your actual values -->
![Proof Coverage](https://img.shields.io/endpoint?url=https://gist.githubusercontent.com/YOUR_USERNAME/YOUR_GIST_ID/raw/lean-coverage-proof.json)
![Def Coverage](https://img.shields.io/endpoint?url=https://gist.githubusercontent.com/YOUR_USERNAME/YOUR_GIST_ID/raw/lean-coverage-def.json)

Proof coverage and definition coverage analysis for Lean 4 projects.

**lean-coverage** answers two questions:
- *"What percentage of my project's theorems and axioms are fully proven?"* (proof completeness)
- *"Which definitions have at least one theorem about them?"* (definition coverage)

## Why this tool exists

Lean's `sorry` tactic lets you close a proof obligation without actually proving it, a useful placeholder during development. But tracking how many `sorry`s remain in a project is surprisingly hard:

- **`#print axioms`** works one declaration at a time, impractical for a whole project
- **`grep sorry`** catches comments and strings, misses transitive dependencies
- **Mathlib's approach** is binary: sorry is forbidden on master. No metric needed when the only acceptable value is 100%

For projects using **sorry-driven development** (sketching out structure first, then filling in proofs over time) there's no way to track progress toward full verification as a number.

Existing ecosystem tools serve different purposes:

| Tool | What it does | What it doesn't do |
|------|-------------|-------------------|
| [SorryDB](https://github.com/SorryDB/SorryDB) | Indexes sorry locations across all public Lean repos for AI benchmarking | Produce per-project coverage metrics |
| [LeanDepViz](https://github.com/cameronfreer/LeanDepViz) | Visualizes declaration dependencies, checks policies | Aggregate into a single coverage number |
| [lean4checker](https://github.com/leanprover/lean4checker) | Replays environment through the kernel to catch metaprogramming exploits | Track sorry usage |
| Mathlib linters | Enforce style and correctness rules | Count or report sorry usage (they skip sorry declarations) |

**lean-coverage** fills this gap: a quantitative proof coverage metric with per-module breakdowns, multiple output formats, and CI integration — analogous to code coverage in software testing.

## Features

- Report what fraction of theorems and axioms are free of `sorry` (and optionally other escape hatches like `native_decide` or user axioms)
- Report which `def`s are referenced by at least one theorem's type (definition coverage)
- Per-module and per-declaration breakdowns
- Terminal, JSON, and one-line output formats
- CI integration with configurable coverage thresholds
- Works with any Lean 4 project without source modifications
- Loads compiled `.olean` files — no re-elaboration needed

## Quick start

Add to your `lakefile.lean`:

```lean
require «lean-coverage» from git
  "https://github.com/didmar/lean-coverage" @ "main"
```

Then run:

```bash
lake exe lean-coverage
```

Or point at a project directory:

```bash
lake exe lean-coverage --project /path/to/my-lean-project
```

## Output formats

### Terminal (default)

```
lean-coverage report: my-project

Module                                   Total  Proven   Sorry Proof Cov   Def Cov
──────────────────────────────────────────────────────────────────────────────────
MyProject.Core                              10      10       0    100.0%     80.0%
MyProject.Proofs                             8       6       2     75.0%    100.0%
MyProject.Utils                              0       0       0    100.0%      0.0%
──────────────────────────────────────────────────────────────────────────────────
TOTAL                                       18      16       2     88.9%     62.5%

Declarations using sorry (2):
  - MyProject.Proofs.lemma_foo (theorem)
  - MyProject.Proofs.lemma_bar (theorem)

Definition coverage: 5/8 definitions referenced by theorems (62.5%)

Uncovered definitions (3):
  - MyProject.Utils.helper (MyProject.Utils)
  - MyProject.Utils.format (MyProject.Utils)
  - MyProject.Utils.parse (MyProject.Utils)
```

### JSON (`--format json`)

```bash
lake exe lean-coverage --format json
```

Produces machine-readable output with full declaration details, suitable for dashboards or further processing.

### One-line (`--format oneline`)

```
lean-coverage: 16/18 declarations proven (88.9%) | 2 sorry, 0 trusted, 0 axiomatic | 5/8 defs covered (62.5%)
```

## CI integration

```yaml
- name: Check proof coverage
  run: lake exe lean-coverage --format oneline --min-coverage 1.0
```

Exit codes:
- `0` — coverage meets or exceeds threshold
- `1` — coverage below threshold

## CLI flags

| Flag | Description |
|------|-------------|
| `--format <terminal\|json\|oneline>` | Output format (default: terminal) |
| `--min-coverage <0.0-1.0>` | Minimum coverage threshold; exit 1 if below |
| `--include <defs,instances,opaques>` | Count additional declaration types beyond theorems |
| `--strict` | Classify declarations depending on non-standard user axioms as `axiomatic` (by default they count as proven) |
| `--module <pattern>` | Only analyze modules matching glob patterns (comma-separated) |
| `--exclude-module <pattern>` | Exclude modules matching glob patterns |
| `--project <path>` | Path to target project (default: current directory) |

## How it works

### Proof completeness

1. Loads the project's compiled environment from `.olean` files via `Lean.importModules`
2. Iterates all constants, filtering to project-local declarations only (excludes stdlib, Mathlib, dependencies)
3. Filters out compiler-generated internals (eliminators, match lemmas, etc.)
4. For each analyzed declaration, computes the transitive axiom closure via `collectAxioms`
5. Classifies each declaration as **proven** or **sorry** (depends on `sorryAx`). With `--strict`, declarations depending on user-declared axioms are classified as **axiomatic** instead of proven
6. Aggregates results by module and outputs the report

The standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are filtered out as declarations and do not affect the verification status of declarations that depend on them.

### Definition coverage

A `def` can be "proven" (no `sorry`) while having zero theorems about it — meaning nobody has verified any property of it. Definition coverage is a complementary metric that answers: *which definitions are actually referenced by theorem statements?*

1. Collects all project `def`s (excluding instances, projections, and compiler-generated definitions)
2. Scans all theorem type expressions (using `Lean.Expr.foldConsts`) to find which `def`s are referenced
3. Reports uncovered definitions — those not mentioned in any theorem's type

**Note:** Ephemeral commands like `#check` are not counted — the tool analyzes compiled `.olean` environments, which only contain persistent declarations. Source-level `#check` support may be added in a future version.
