JAR := $(shell ls ~/.vscode/extensions/tlaplus.vscode-ide-*/tools/tla2tools.jar 2>/dev/null | sort -V | tail -1)
TLC := java -XX:+UseParallelGC -cp $(JAR) tlc2.TLC
SPEC := StorageDivergence.tla
CFG  := StorageDivergence.cfg

.PHONY: check clean

check:
	$(TLC) $(SPEC) -config $(CFG) -workers auto

clean:
	rm -rf states/
