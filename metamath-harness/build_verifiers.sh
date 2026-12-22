#!/usr/bin/env bash
# metamath-harness build_verifiers.sh 1.1.0 (2026-12-22). 1.0.0 is the script with which milestone M1 was met on 2026-10-15.
# build_verifiers.sh WORK_DIR — fetch and build the six Metamath verifiers that metamath/set.mm's own CI runs
# (.github/workflows/verifiers.yml), plus set.mm itself at a pinned commit.
# 1.1.0: every verifier is pinned. checkmm, mmj2 and mmverify.py are fetched at a full commit and
# each fetched file must have the sha256 below; metamath-exe and metamath-knife are fetched at a full commit; smetamath
# stays at crates.io version 3.0.0 (its dependencies are resolved at build time). The commits are those that the
# runs of 2026-12-22 used.
# set.mm itself is pinned to the commit below.

SETMM_REV=405ce8897374f337393b19d25a128fdc52210fec   # set.mm 2026-10-11 (#5532); full sha: GitHub fetches by full sha only
JDK11_TGZ=zulu11.90.205-ca-jdk11.0.32.1-linux_x64.tar.gz   # what actions/setup-java gives for zulu 11 (2026-10)
CHECKMM_REV=c1c7245365894996c272ae29cc6bd27cfa47a714       # EricSchmidt-119/checkmm
CHECKMM_SHA=c90add1f3cf142cc38c8bf6c3f0fa7879a3ed7c9ceee2d67a8ca91f898f62af1
METAMATH_EXE_REV=580b4bd5ae6f2a0d746398b0033cddccba1b418b  # metamath/metamath-exe
KNIFE_REV=3d7d754f8cf46e1a503bcc1e8ef7e5012788d264         # metamath/metamath-knife
SMETAMATH_VERS=3.0.0                                       # crates.io
MMJ2_REV=c8dd05548139c7003220caedde65a7abe44a00bf          # digama0/mmj2
MMJ2_SHAS="a2d0bb19372d6347c65abeaf5d14a5d6c859025bfc0c89259cecc5751fc86e8c mmj2.jar
8356ebb10f5718fd0aeef7eabe3f94aedd58fd94cae4ebe3c4beba94fc5a7aa4 macros/definitionCheck.js
a5e00e0a205830fbe86a391b51595e86fe93d7f44983e57f164cff656b8abafb macros/init.js
d041336ae352959e5ab5a39a41c94d3f4ecd192251bf272690db5d23a27f81af macros/showDiscouraged.js"
MMVERIFY_REV=63a2aa3815cd5bf67892dbfc7f2048cbb177524c      # david-a-wheeler/mmverify.py
MMVERIFY_SHA=a1586636b9f3b8378932e129a1a8299dab8ad39098eca22480583947d1f644b8
die() { printf 'build_verifiers: %s\n' "$*" >&2; exit 2; }
log() { printf '[%s] %s\n' "$(date -u +%FT%TZ)" "$*"; }
(( $# == 1 )) || die "usage: $0 WORK_DIR"
work=$1; mkdir -p "$work/bin" || die "cannot create $work"; cd "$work" || die "cannot cd $work"
export PATH="$work/bin:$HOME/.cargo/bin:$PATH"
status=0
step() { local name=$1; shift; log "== $name"; if "$@"; then log "   ok: $name"; else log "   FAILED: $name"; status=1; fi; }

raw() {  # raw OWNER/REPO REV PATH OUT SHA256: one file at a commit, refused if its hash is not the pinned one
  curl -sSfL -o "$4" "https://raw.githubusercontent.com/$1/$2/$3" || return 1
  printf '%s  %s\n' "$5" "$4" | sha256sum -c --quiet - && log "   $3 at $1 $2, sha256 as pinned"
}
at_commit() {  # at_commit DIR URL REV: a checkout of one commit
  [[ -d $1/.git ]] || git init -q "$1" || return 1
  git -C "$1" fetch -q --depth 1 "$2" "$3" && git -C "$1" checkout -q --force --detach FETCH_HEAD || return 1
  [[ $(git -C "$1" rev-parse HEAD) == "$3" ]] && log "   $1 at $3"
}
get_setmm() {
  [[ -d set.mm/.git ]] || git init -q set.mm || return 1
  git -C set.mm remote get-url origin >/dev/null 2>&1 || git -C set.mm remote add origin https://github.com/metamath/set.mm
  # one commit only (about 33 MB); never fall back to the full history (measured: over 9 GB)
  if [[ $(git -C set.mm rev-parse -q --verify HEAD 2>/dev/null) != "$SETMM_REV" ]]; then
    git -C set.mm fetch -q --depth 1 origin "$SETMM_REV" || return 1
    git -C set.mm checkout -q --detach FETCH_HEAD || return 1
  fi
  log "   set.mm at $(git -C set.mm rev-parse HEAD)"
}
build_checkmm() {
  raw EricSchmidt-119/checkmm "$CHECKMM_REV" checkmm.cpp checkmm.cpp "$CHECKMM_SHA" && g++ -O2 -o bin/checkmm checkmm.cpp
}
build_metamath_exe() {
  at_commit metamath-exe https://github.com/metamath/metamath-exe "$METAMATH_EXE_REV" || return 1
  gcc -O2 -o bin/metamath metamath-exe/src/*.c -lm
}
build_smetamath() { cargo install -q smetamath --vers "$SMETAMATH_VERS" --root "$work" >/dev/null 2>&1; }
build_knife() {
  at_commit metamath-knife https://github.com/metamath/metamath-knife "$KNIFE_REV" || return 1
  ( cd metamath-knife && cargo build -q --release ) && ln -sf "$work/metamath-knife/target/release/metamath-knife" bin/metamath-knife
}
build_mmj2() {
  mkdir -p mmj2/macros && cd mmj2 || return 1
  local sha f
  while read -r sha f; do raw digama0/mmj2 "$MMJ2_REV" "mmj2jar/$f" "$f" "$sha" || return 1; done <<< "$MMJ2_SHAS"
  cd "$work"
}
build_java11() {  # set.mm's CI runs mmj2 on Zulu JDK 11: its macros need the Nashorn JavaScript engine, gone after JDK 14
  [[ -x jdk11/bin/java ]] && return 0
  curl -sSfL -o "$JDK11_TGZ" "https://cdn.azul.com/zulu/bin/$JDK11_TGZ" || return 1
  log "   $JDK11_TGZ sha256 $(sha256sum "$JDK11_TGZ" | cut -d' ' -f1)"
  mkdir -p jdk11 && tar -xzf "$JDK11_TGZ" -C jdk11 --strip-components=1 && rm -f "$JDK11_TGZ"
}
build_mmverify() {
  raw david-a-wheeler/mmverify.py "$MMVERIFY_REV" mmverify.py mmverify.py "$MMVERIFY_SHA" || return 1
  sed -E '/^ *vprint\(/d' mmverify.py > bin/mmverify.faster.py && chmod a+x bin/mmverify.faster.py   # as set.mm's CI does
}

step "set.mm @ $SETMM_REV" get_setmm
step checkmm build_checkmm
step metamath.exe build_metamath_exe
step smetamath build_smetamath
step metamath-knife build_knife
step "Zulu JDK 11" build_java11
step mmj2 build_mmj2
step mmverify.py build_mmverify
log "versions:"; { checkmm 2>&1 | head -n 2; echo exit | metamath 2>&1 | head -n 1; smetamath --version 2>&1; metamath-knife --version 2>&1; "$work/jdk11/bin/java" -version 2>&1 | head -n 1; } | sed 's/^/   /'
exit "$status"
