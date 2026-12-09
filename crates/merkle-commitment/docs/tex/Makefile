SHELL := /bin/sh

BOOK_URL := https://github.com/hash-based-snargs-book/hash-based-snargs-book.git
BOOK_REV := 305fa3d9d19ee6dba135de64b3156d1760df8426
BOOK_DIR := .build/hash-based-snargs-book
BOOK_READY := $(BOOK_DIR)/.ready-$(BOOK_REV)
DRIVER := $(BOOK_DIR)/textbook_chapter_draft.tex

.DEFAULT_GOAL := all

.PHONY: all pdf construction clean

all: pdf

$(BOOK_READY):
	@command -v git >/dev/null || { echo "error: git is required" >&2; exit 1; }
	@mkdir -p .build
	@if [ ! -d "$(BOOK_DIR)/.git" ]; then \
		git clone --no-checkout "$(BOOK_URL)" "$(BOOK_DIR)"; \
	fi
	@git -C "$(BOOK_DIR)" fetch --depth=1 origin "$(BOOK_REV)"
	@git -C "$(BOOK_DIR)" checkout --detach --force "$(BOOK_REV)"
	@touch "$@"

$(DRIVER): $(BOOK_READY) Makefile
	@{ \
		sed -n '1,/^\\begin{document}/p' "$(BOOK_DIR)/snargs-book.tex"; \
		printf '%s\n' \
			'\mainmatter' \
			'\setcounter{chapter}{17}' \
			'\setcounter{page}{184}' \
			'\input{../../textbook_chapter_draft.tex}' \
			'\end{document}'; \
	} > "$@"

pdf: textbook_chapter_draft.tex $(DRIVER)
	@command -v latexmk >/dev/null || { echo "error: latexmk is required" >&2; exit 1; }
	@command -v lualatex >/dev/null || { echo "error: lualatex is required" >&2; exit 1; }
	@command -v biber >/dev/null || { echo "error: biber is required" >&2; exit 1; }
	@cd "$(BOOK_DIR)" && { \
		latexmk \
			-pdf \
			-pdflatex="lualatex -synctex=1 -interaction=nonstopmode -file-line-error -recorder" \
			textbook_chapter_draft.tex > textbook_chapter_draft.build.log 2>&1 || { \
				status=$$?; \
				tail -n 80 textbook_chapter_draft.build.log >&2; \
				exit $$status; \
			}; \
	}
	@cp "$(BOOK_DIR)/textbook_chapter_draft.pdf" textbook_chapter_draft.pdf
	@cp "$(BOOK_DIR)/textbook_chapter_draft.synctex.gz" textbook_chapter_draft.synctex.gz
	@echo "wrote $(CURDIR)/textbook_chapter_draft.pdf"

# The short construction document: plain pdfLaTeX, no downloads.
construction: construction.tex
	@pdflatex -interaction=nonstopmode -halt-on-error construction.tex > construction.build.log 2>&1 \
		&& pdflatex -interaction=nonstopmode -halt-on-error construction.tex >> construction.build.log 2>&1 \
		|| { tail -n 40 construction.build.log >&2; exit 1; }
	@rm -f construction.aux construction.log construction.out construction.build.log
	@echo "wrote $(CURDIR)/construction.pdf"

clean:
	@if [ -d "$(BOOK_DIR)" ]; then \
		cd "$(BOOK_DIR)" && latexmk -C textbook_chapter_draft.tex; \
	fi
