# Checking costs

This branch holds one file of data, `instructions.json`: for the proof export of each FLT speedrun
record (by its SHA-256), the number of instructions that Lean's kernel executes to check it. The
workflow `.github/workflows/cost.yml` on `main` adds the counts of new records, and the leaderboard
page shows them for information.

The branch has no history in common with `main` and is never merged. `site/README.md` on `main` says
what is counted, and `.github/SETUP.md`, section 8.9, how to remove a wrong count.
