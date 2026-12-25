---
date: 2026-12-25
status: settled
---
The documentation has one source for two readers, people and AI agents, and its equations are LaTeX.

- Tony asked for a source that agents read easily beside pages laid out for people, and for equations that show properly both on GitHub and on the site.
- `docs/*.md` is that source. The build makes a page for people, the same Markdown for programs, and `llms.txt`, so that none of them can fall behind the others.
- Some forms of LaTeX that are right on the site come out wrong on GitHub. The build stops at those and says what to write instead.
- How to write them: [Documentation in `AGENTS.md`](../../../AGENTS.md#documentation).
