PYTHON ?= python3
PAPERS := $(wildcard papers/*/paper.tex)

.PHONY: verify proofs tests papers

verify: proofs tests

proofs:
	lake env $(PYTHON) scripts/verify.py

tests:
	$(PYTHON) tests/check_cooperation.py
	$(PYTHON) tests/check_marginals.py

papers:
	@set -e; for source in $(PAPERS); do \
		(cd "$$(dirname "$$source")" && tectonic paper.tex); \
	done
