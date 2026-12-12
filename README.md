# lean-coverage

![Proof Coverage](https://img.shields.io/endpoint?url=https://gist.githubusercontent.com/didmar/a5a29f92301105e66b8453a907293216/raw/lean-coverage-proof.json)
![Def Coverage](https://img.shields.io/endpoint?url=https://gist.githubusercontent.com/didmar/a5a29f92301105e66b8453a907293216/raw/lean-coverage-def.json)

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
| [leancov](https://github.com/LeanNative/leancov) | Runtime line/branch coverage: instruments source, runs your test executables, records which branches execute | Tell you whether code is *proven* — it measures what tests run, not what theorems establish |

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

### Option 1: Standalone CLI install (recommended — no `lakefile.lean` changes)

```bash
curl -fsSL https://raw.githubusercontent.com/didmar/lean-coverage/main/scripts/install.sh | sh
```

Then run `lean-coverage` in any built Lean 4 project (even if it uses a different `lean-toolchain` — `lean-coverage` automatically builds and caches a matching runner via `elan`):

```bash
lake build
lean-coverage
```

### Option 2: GitHub Action (no `lakefile.lean` changes)

```yaml
- uses: actions/checkout@v7
- uses: leanprover/lean-action@v1
  with:
    auto-config: false
    build: true
- uses: didmar/lean-coverage@main
  with:
    strict: true
    min-coverage: '1.0'
    min-def-coverage: '0.8'
```

### Option 3: Lake dependency

Add to your `lakefile.lean`:

```lean
require «lean-coverage» from git
  "https://github.com/didmar/lean-coverage" @ "main"
```

Then run:

```bash
lake update
lake exe lean-coverage
```

Or point at any Lean 4 project directory:

```bash
lean-coverage --project /path/to/my-lean-project
```

`lean-coverage` has zero external Lake dependencies and is tested across Lean 4.20–4.36.

## Output formats

### Terminal (default)

```
lean-coverage report: my-project

Module                                     Total  Proven   Sorry Proof Cov     Def Cov (All)
────────────────────────────────────────────────────────────────────────────────────────────
MyProject.Core                                10      10       0    100.0%     80.0% (80.0%)
MyProject.Proofs                               8       6       2     75.0%                 -
MyProject.Utils                                0       0       0         -      0.0% (0.0%)
────────────────────────────────────────────────────────────────────────────────────────────
TOTAL                                         18      16       2     88.9%     62.5% (55.6%)

Declarations with direct sorry (1):
  - MyProject.Proofs.lemma_foo (theorem)

Declarations transitively depending on sorry (1):
  - MyProject.Proofs.lemma_bar (theorem)

Definition coverage: 5/8 pure definitions referenced by proven theorems (62.5%) (all defs: 5/9, 55.6%)

Uncovered pure definitions (3):
  - MyProject.Utils.helper (MyProject.Utils)
  - MyProject.Utils.format (MyProject.Utils)
  - MyProject.Utils.parse (MyProject.Utils)

Uncovered IO definitions (1):
  - MyProject.Utils.runCli (MyProject.Utils)
```

### JSON (`--format json`)

```bash
lean-coverage --format json
```

Produces machine-readable output with full declaration details, direct vs. transitive `sorry` lists, and pure/all definition coverage metrics.

### One-line (`--format oneline`)

```
lean-coverage: 16/18 declarations proven (88.9%) | 2 sorry (1 direct, 1 transitive), 0 trusted, 0 axiomatic | 5/8 pure defs covered (62.5%) (all: 5/9, 55.6%)
```

## CI integration

Use the reusable GitHub Action (writes a Markdown report to the job summary and exposes `proof-coverage`, `def-coverage`, `all-def-coverage`, `proven`, `total`, `sorry`, `direct-sorry`, and `json-file` outputs):

```yaml
- name: Check proof and definition coverage
  id: coverage
  uses: didmar/lean-coverage@main
  with:
    strict: true
    min-coverage: '1.0'
    min-def-coverage: '0.8'
```

Or run the CLI directly:

```yaml
- name: Check proof coverage
  run: lake exe lean-coverage --format oneline --strict --min-coverage 1.0 --min-def-coverage 0.8
```

Exit codes:
- `0` — coverage meets or exceeds all configured thresholds
- `1` — proof or definition coverage is below threshold (including `0` declarations/definitions when a threshold `> 0` is set)
- `2` — invalid CLI arguments

## Coverage badges

You can add dynamic shields.io badges to your README that update automatically on each push.

### Setup

1. **Create a public [GitHub Gist](https://gist.github.com)** with a dummy file (any content). Note the gist ID from the URL.

2. **Create a [classic Personal Access Token](https://github.com/settings/tokens)**: click "Generate new token (classic)", give it a name (e.g. `coverage-badge`), check only the **`gist`** scope, and generate it. Copy the token — it won't be shown again.

3. **Add the token as a repo secret**: go to your repo's Settings > Secrets and variables > Actions > New repository secret, name it `GIST_SECRET`.

4. **Add this workflow** to `.github/workflows/coverage-badge.yml`:

```yaml
name: Coverage Badge

on:
  push:
    branches: [main]

jobs:
  update-badge:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v7

      - name: Install Lean and build
        uses: leanprover/lean-action@v1
        with:
          auto-config: false
          build: true

      - name: Run lean-coverage
        run: |
          OUTPUT=$(lake exe lean-coverage --format json)
          PROOF=$(echo "$OUTPUT" | jq -r '.summary.coverage')
          DEF=$(echo "$OUTPUT" | jq -r '.summary.defCoverage')
          echo "PROOF_COV=$PROOF" >> "$GITHUB_ENV"
          echo "DEF_COV=$DEF" >> "$GITHUB_ENV"
          PROOF_NUM=$(echo "$PROOF" | tr -d '%')
          DEF_NUM=$(echo "$DEF" | tr -d '%')
          echo "PROOF_COV_NUM=$PROOF_NUM" >> "$GITHUB_ENV"
          echo "DEF_COV_NUM=$DEF_NUM" >> "$GITHUB_ENV"

      - name: Compute badge colors
        run: |
          for METRIC in PROOF DEF; do
            if [ "$METRIC" = "PROOF" ]; then
              VAL=${{ env.PROOF_COV_NUM }}
            else
              VAL=${{ env.DEF_COV_NUM }}
            fi
            if [ "$VAL" = "N/A" ]; then
              COLOR=lightgrey
            elif [ "$(echo "$VAL >= 80" | bc -l)" -eq 1 ]; then
              COLOR=brightgreen
            elif [ "$(echo "$VAL >= 60" | bc -l)" -eq 1 ]; then
              COLOR=yellow
            elif [ "$(echo "$VAL >= 40" | bc -l)" -eq 1 ]; then
              COLOR=orange
            else
              COLOR=red
            fi
            echo "${METRIC}_COLOR=$COLOR" >> "$GITHUB_ENV"
          done

      - name: Update proof coverage badge
        uses: schneegans/dynamic-badges-action@v1.9.0
        with:
          auth: ${{ secrets.GIST_SECRET }}
          gistID: <YOUR_GIST_ID>
          filename: lean-coverage-proof.json
          label: proof coverage
          message: ${{ env.PROOF_COV }}
          color: ${{ env.PROOF_COLOR }}

      - name: Update def coverage badge
        uses: schneegans/dynamic-badges-action@v1.9.0
        with:
          auth: ${{ secrets.GIST_SECRET }}
          gistID: <YOUR_GIST_ID>
          filename: lean-coverage-def.json
          label: def coverage
          message: ${{ env.DEF_COV }}
          color: ${{ env.DEF_COLOR }}
```

Replace `<YOUR_GIST_ID>` with the hex ID from your gist URL. You can drop the second badge step if you only want the proof coverage badge.

5. **Add badges to your README**:

```markdown
![Proof Coverage](https://img.shields.io/endpoint?url=https://gist.githubusercontent.com/<USER>/<GIST_ID>/raw/lean-coverage-proof.json)
![Def Coverage](https://img.shields.io/endpoint?url=https://gist.githubusercontent.com/<USER>/<GIST_ID>/raw/lean-coverage-def.json)
```

Badges update within ~5 minutes of a push to `main` (shields.io caching).

## CLI flags

| Flag | Description |
|------|-------------|
| `--format <terminal\|json\|oneline>` | Output format (default: terminal) |
| `--min-coverage <0.0-1.0>` | Minimum proof coverage threshold; exit 1 if below |
| `--min-def-coverage <0.0-1.0>` | Minimum pure definition coverage threshold; exit 1 if below |
| `--include <defs,instances,opaques>` | Count additional declaration types beyond theorems |
| `--no-exclude <literals,syntax,deprecated>` | Keep defs that definition coverage excludes by default: literal-valued constants such as `def baz := 64` or `def defaultConfig : Config := { foo := "…", bar := 3 }` (`literals`), parser defs generated by `syntax`/`notation`/`macro`/`elab`/`declare_syntax_cat` (`syntax`), and `@[deprecated]` defs (`deprecated`) |
| `--public-only` | Leave `private` definitions, instances and opaques out of `--include` output and the def-coverage denominator, to measure only the public API. Private theorems still count |
| `--strict` | Classify `native_decide` declarations as `trusted` and user-axiom declarations as `axiomatic` (by default they count as proven) |
| `--module <pattern>` | Only analyze modules matching glob patterns (comma-separated) |
| `--exclude-module <pattern>` | Exclude modules matching glob patterns from the report and from def coverage (their proven theorems still count as evidence for other modules' defs) |
| `--test-module <pattern>` | Mark test/spec modules (glob patterns): their theorems are reported and count as evidence, but their definitions (test helpers) are not part of def coverage |
| `--project <path>` | Path to target project (default: current directory) |

## How it works

### Proof completeness

1. Resolves `.olean` search paths from Lake (`lake env printenv LEAN_PATH`, handling local path dependencies, workspaces, and custom build directories) and loads the compiled environment via `Lean.importModules`
2. Iterates all constants, filtering to project-local declarations only (excludes stdlib, Mathlib, dependencies)
3. Filters out compiler-generated internals (eliminators, match lemmas, etc.). `private` declarations are *not* treated as internals: their `_private.<Module>.0.` prefix is stripped before the check, and they are reported as `name (private)` (in JSON: the plain `name` plus `"private": true`)
4. Computes the transitive axiom closure via a memoized Tarjan SCC traversal
5. Classifies each declaration as **proven** or **sorry** (distinguishing direct `sorry`s from declarations that only depend on `sorry` transitively). With `--strict`, declarations depending on `native_decide` (`Lean.trustCompiler` / `Lean.ofReduceBool` / `Lean.ofReduceNat` / `*.native_decide.*`) are classified as **trusted**, and those depending on user-declared axioms are classified as **axiomatic** instead of proven
6. Aggregates results by module (sorted deterministically) and outputs the report

The standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are filtered out as declarations and do not affect the verification status of declarations that depend on them.

### Definition coverage

A `def` can be "proven" (no `sorry`) while having zero theorems about it — meaning nobody has verified any property of it. Definition coverage is a complementary metric that answers: *which definitions are actually referenced by proven theorem statements?*

1. Collects all safe value-level project `def`s (excluding instances, projections, `unsafe` defs, `where`-block helpers, type aliases/type families returning `Type u`, literal-valued constants, whose value computes nothing: a scalar literal such as `def version := "1.0"` or `def maxRetries := 3`, or a constructor application of literals such as `def defaultConfig : Config := { foo := "…", bar := 3 }`, `some 3`, `Color.red` or `["json", "text"]` (references to other defs, function calls and functions are kept), parser defs generated by `syntax`/`notation`/`macro`/`elab`/`declare_syntax_cat`, `@[deprecated]` aliases, and compiler-generated definitions; these last three exclusions can be turned off with `--no-exclude literals,syntax,deprecated`), distinguishing pure defs from IO/effectful defs (`IO`, `EIO`, `BaseIO`, `EST`, monad transformers wrapping them, and `abbrev` monad stacks such as `CoreM`/`MetaM`/`ReaderT _ IO`)
2. Scans all **proven** user theorem type expressions (using `Lean.Expr.foldConsts`) to find which `def`s are referenced (`sorry`'d theorems — and under `--strict`, `native_decide`/axiomatic theorems — do not count as covering definitions)
   - `private` declarations count like public ones: privacy controls visibility to other files, not whether code needs verifying. This matters with Lean's module system, where every declaration not marked `public` is private by default. Note that coverage is not transitive: a theorem about a public def does not cover the private helpers it calls. Pass `--public-only` to leave private defs out of the denominator and measure only the public API (private theorems still count as covering)
   - Theorems count as evidence wherever they live, including modules excluded with `--module`/`--exclude-module`. Definitions in test modules (`--test-module`) are scaffolding rather than code under verification, so they are left out of the denominator; mark modules holding proofs about your library (e.g. `--test-module 'MyLibTest.*'`) to keep their helpers from counting
   - `@[extern]` and `@[implemented_by]` defs count like any other def, but theorems about them cover the Lean body, not the code that runs. The kernel only ever sees the body, which acts as the function's specification; compiled code always calls the C function or the replacement def instead (the body is not a fallback). A covered `@[extern] def` therefore means "its specification is pinned by theorems", while the native implementation matching that specification remains trusted, like the compiler. An `@[extern] opaque` has no body to reason about, so it is not counted
3. Reports **pure def coverage** as the primary metric alongside **all-def coverage** (including `IO` defs) in parentheses when `IO` defs are present, and lists uncovered pure and `IO` definitions separately

### What does not count as coverage: `#guard`, `example`, `#check`

Only proven `theorem`s cover definitions. Checks written as `#guard`, `#guard_msgs`, `example` or `#check` do not, for two reasons:

- **They are not stored.** These commands run during elaboration and leave no declaration behind. lean-coverage reads compiled `.olean` environments, which only contain persistent declarations, so it cannot see them.
- **`#guard` is a test, not a proof.** `#guard e` evaluates a `Bool` with the compiler and interpreter, on one concrete input, and fails the build if it is `false`. The kernel never checks it, it trusts `@[implemented_by]`/`@[extern]` overrides, and unlike `native_decide` it records no axiom. Counting it would mix "tested on one input" into "proven", which is the distinction this tool exists to measure.

Projects that test mostly with `#guard` and `example` (as test suites such as Batteries' do) will see low definition coverage even when they are well tested. To have a check count, state it as a `theorem`, e.g. `theorem f_two : f 2 = 4 := by decide`. If what you want is runtime test coverage of your executables, use a tool such as [leancov](https://github.com/LeanNative/leancov) alongside this one.
