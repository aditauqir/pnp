# Copyright (C) 2026 Adi (Noor Tauqir) — SPDX-License-Identifier: AGPL-3.0-only
#
# Four-stage verify driver (delegates to verify.ps1 so Windows/PowerShell and
# POSIX/mingw32-make behave identically).
#
#   mingw32-make verify                 -> all three witnesses
#   mingw32-make verify NAME=0x377a     -> one witness
#   mingw32-make verify-0x377a          -> one witness (shortcut)
#   mingw32-make verify-0x6996
#   mingw32-make verify-0x29d6

PS := powershell -NoProfile -ExecutionPolicy Bypass -File

.PHONY: verify verify-all verify-0x377a verify-0x6996 verify-0x29d6 help

verify:
	$(PS) verify.ps1 $(if $(NAME),-Name $(NAME),)

verify-all:
	$(PS) verify.ps1

verify-0x377a:
	$(PS) verify.ps1 -Name 0x377a

verify-0x6996:
	$(PS) verify.ps1 -Name 0x6996

verify-0x29d6:
	$(PS) verify.ps1 -Name 0x29d6

verify-%:
	$(PS) verify.ps1 -Name $*

help:
	@echo "mingw32-make verify [NAME=0x377a|0x6996|0x29d6]"
