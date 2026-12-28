# LeanCAP 1.0.0

Dedicated to Mosche and Mitzie.

## Scope

The 1.0 source release freezes eight CLI commands, three versioned JSON schemas and eleven Lean signatures. See API.md and rc/public.expected. The 90 library modules are unchanged from v0.11.0 (local history 5c0de87e45dce4a3c7dff08acd7d3d0447c08859). The GitHub repository starts from a separate source import. Library files have no dependency on either Git history.

The release includes a rational downstream fixture, locked dependencies, Linux installation scripts, a CI workflow, an independent geometry check, and a nine-page article in manuscript/LeanCAP.pdf. The self-contained manuscript source uses XeLaTeX. From manuscript/ run twice

    SOURCE_DATE_EPOCH=1798416000 xelatex -halt-on-error LeanCAP.tex

The original build used XeTeX from Debian TeX Live 2025/dev and Latin Modern. Other TeX distributions can produce different PDF bytes. The original software is distributed under Apache 2.0. See LICENSE and NOTICE for scope. The manuscript and third-party dependencies are excluded from this grant.

## Reproducing the checks

1. Follow README.md in a new extraction. Keep earlier project objects out of LEAN_PATH. The engine path builds 25 modules, checks a coupled fold, and installs a project-local CLI. Run bash rc/reproduce.sh to repeat discovery, export and Lean checking from outside the checkout.
2. Run python3 -S rc/geometry.py. It checks 30 box inclusions by corner enumeration, including the projection of each isolated fold. It also rejects a deliberately enlarged box for each model. The script does not certify zeros.
3. For all historical examples follow the full-suite instructions in README.md. The sequential build is intentional. Parallel compilation of large certificate modules can exhaust available memory. After a full build run sha256sum -c evidence/objects.sha256 to compare with this host's Lean objects. A binary mismatch requires investigation and may reflect differences in the build environment.
4. Compare the generated original equations, signs, scales and variable order against the intended model. The parser and numerical search are outside the formal proof. Read the local hypotheses of the general theorems before using them.
5. Reconstruct the archive with python3 rc/package.py ../copy.zip and compare it to the original using cmp. The script checks every file listed in SHA256SUMS, fixes metadata and stores without compression. This reproduces an archive containing an existing run log. New runs have different timings and temporary paths.

## Verification boundary

Local builds used a fresh project tree on a single Linux host with preinstalled Lean 4.28.0 and cached Mathlib dependencies. A separate no-cache Python install downloaded both hash-pinned packages successfully. The upstream Mathlib Git fetch failed TLS verification on this host. No certificate checks were disabled. The GitHub workflow and the local build are distinct. A zero-step Actions run supplies no evidence about the code. Hosted CI is not part of the local verification claim.

The matrix checks and the exact model-specific controls are independent computations. Kernel replay uses Lean's own checker in an environment that excludes the target modules. This is neither an independent type-checker implementation nor an external third-party replication. The axiom audit permits propext, Classical.choice and Quot.sound. Counts include generated auxiliary declarations, not only mathematical results.

[Hosted run 3](https://github.com/marchonmarchon/LeanCAP/actions/runs/52251798383) passed installation, fixture reproduction, regressions, full library rebuild, replay and lockfile checks at commit `cf22bf7`. This run predates the installer improvements and outbreak tutorial. For later commits, check the Actions tab for the corresponding run and whether the full suite ran.
