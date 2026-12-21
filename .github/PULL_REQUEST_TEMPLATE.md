<!--
Submissions: keep this checklist. The judge reports on this pull request after a
maintainer has approved the build. Rules: RULES.md. Questions: Discussions.
For changes to the judge, the site or the workflows, delete the checklist and describe the change.
-->

**What changed** (one or two sentences; the one-line summary for the leaderboard goes in `submissions/YOUR-GITHUB-LOGIN.json`):

**Leaderboard:** main (`proof/`) / from the axioms (`proof-axioms/`) / both

- [ ] This pull request changes only Lean files under `proof/` or `proof-axioms/`, and one file `submissions/YOUR-GITHUB-LOGIN.json` named after my GitHub user name.
- [ ] Every directory I changed is meant as a new record of its leaderboard (a changed directory that is not a record fails the whole pull request).
- [ ] I added that file, or updated it if I have submitted before, and checked the name, the AI models (or `[]`) and the one-sentence summary that will appear on the leaderboard.
- [ ] I built the proof locally (`lake build +FLT` in the directory) and scored it as described in `judge/README.md`; the score is strictly smaller than the current record of that leaderboard.
- [ ] I have the right to release this work under the Apache License 2.0, as the rest of this repository is, and I do so.

Score measured locally (canonical bytes), per leaderboard:
