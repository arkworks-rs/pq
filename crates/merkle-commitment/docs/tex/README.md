# Documents

> **This README is written for coding agents, not for people.** It is terse
> and exact on purpose. The text for humans is
> [HUMANS.md](../../HUMANS.md).

- `construction.pdf`: the construction as implemented, for engineers. Rebuild
  with `make -C crates/merkle-commitment/docs/tex construction` (pdfLaTeX only).
- `textbook_chapter_draft.pdf`: a draft textbook chapter with the full
  definitions and security proofs. Build instructions follow.

# Building the Chapter 18 rewrite

The checked-in PDF can be read without installing TeX. To regenerate it, run
this command from the repository root:

```sh
make -C crates/merkle-commitment/docs/tex
```

The build downloads the pinned upstream textbook source into the ignored
`docs/tex/.build/` directory, uses its document class and macro definitions to
compile only the rewritten Chapter 18, and writes `textbook_chapter_draft.pdf` and
`textbook_chapter_draft.synctex.gz` beside `textbook_chapter_draft.tex`.

The required tools are `git`, `make`, `latexmk`, LuaLaTeX, and Biber. TeX Live
2024 or newer is recommended by the upstream textbook; the build also works
with the TeX Live 2023 installation currently used to validate this repository.

Run `make -C crates/merkle-commitment/docs/tex clean` to remove intermediate
TeX products while retaining the downloaded source cache and checked-in PDF.

If you depend on `ark-mc`, or learn anything from its code, please [star this repository on GitHub](https://github.com/arkworks-rs/pq).
