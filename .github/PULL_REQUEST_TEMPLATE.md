<!--
Submissions: keep this checklist. The judge reports on this pull request after a
maintainer has approved the build. Rules: RULES.md. Questions: Discussions.
For changes to the judge, the site or the workflows, delete the checklist and describe the change.
-->

**What changed**, in one or two sentences (the one-line summary for the leaderboard goes in `submissions/YOUR-GITHUB-LOGIN.json`):

**Leaderboards entered** (keep the lines of the directories you changed, with the score you measured, and delete the others):

- Bytes above Mathlib (`proof/`): canonical bytes above the frozen base =
- Bytes from the axioms (`proof-axioms/`): canonical bytes from the axioms =
- Source tokens (`proof-tokens/`): tokens =
- Checking cost (`proof-cost/`): instructions =
- Lines of code (`proof-lines/`): lines =   , tokens =

Each line claims that the proof in that directory is valid and that its score is small enough for a new record of that leaderboard: at least 0.5% smaller than the current record (RULES.md, section 7).

- [ ] This pull request changes only Lean files under `proof/`, `proof-axioms/`, `proof-tokens/`, `proof-cost/` or `proof-lines/`, and one file `submissions/YOUR-GITHUB-LOGIN.json` named after my GitHub user name, or `submissions/YOUR-GITHUB-LOGIN.TAG.json` with a tag of my choice, and no other open pull request of mine changes that file.
- [ ] Every directory I changed is meant as a new record of its leaderboard (a changed directory that is not a record fails the whole pull request).
- [ ] I added that file, or updated it if I have submitted before, and checked the name, the AI models (or `[]`) and the one-sentence summary that will appear on the leaderboard.
- [ ] For `proof/` and `proof-axioms/`: I built the proof locally (`lake build +FLT` in the directory) and scored it as described in `judge/README.md`.
- [ ] For `proof-tokens/`: `python3 judge/flttokens.py check --dir proof-tokens` prints `flttokens check: ok`, `python3 judge/flttokens.py count --dir proof-tokens` gives the number of tokens above, and the proof builds with `lake build +FLT` in `proof-tokens/`.
- [ ] For `proof-cost/`: I built and exported the proof locally and counted its instructions as described in `judge/README.md`. The judge's count decides, and it will differ a little from mine (RULES.md, section 5.5).
- [ ] For `proof-lines/`: `python3 judge/lines/local.py proof-lines` reports no broken rule and gives the number of lines above, and not more tokens than the current record has, and the proof builds with `lake build +FLT` in `proof-lines/`, which has a Lean and a Mathlib of its own.
- [ ] I have the right to release this work under the Apache License 2.0, as the rest of this repository is, and I do so.
