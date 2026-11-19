# ZeClever

ZeClever implements Zcash wire decoding, transaction digests, block validation,
fork-aware replay, and peer sync and serving from a local block archive. It handles
historical Sprout, Overwinter, and Sapling transaction encodings as well as v5 and v6,
including Orchard and Ironwood.

The application and test runner are CleverLang. BLAKE2b uses Clever's crypto library with the
16-byte personalization field. Building a native executable uses Clever's standard C backend and
system runtime. ZeClever adds no handwritten foreign code, foreign crypto library, or orchestration
script. [ZIP 225](https://zips.z.cash/zip-0225) · [ZIP 244](https://zips.z.cash/zip-0244) · [ZIP 229](https://zips.z.cash/zip-0229)

## Build and use

From the CleverLang repository root, after building `clever` with `lake build`, use this
two-step build on Linux with GCC. `CC=true` leaves the compiler-generated C file
for the subsequent command. The GNU feature macro exposes the standard host API, and
`CLEVER_CHECK_ASSUMES` checks compiler assumptions at runtime without requiring Clang's
`__builtin_assume`.

```sh
mkdir -p out/zeclever
CC=true .lake/build/bin/clever c apps/zeclever/main.clv --exe -o out/zeclever/zeclever
cc -std=c11 -O2 -D_GNU_SOURCE -DCLEVER_CHECK_ASSUMES \
  out/zeclever/zeclever.c runtime/clever_rt.c -o out/zeclever/zeclever -pthread
out/zeclever/zeclever < transaction.bin
```

On macOS, Clever's usual `CC=clang ... c ... --exe` command builds the executable in one step.

| Invocation | Behavior |
|---|---|
| `zeclever < transaction.bin` | Prints the txid and authorizing-data digest in wire order. For pre-v5 transactions the auth value is ZIP 244's block-tree placeholder. |
| `zeclever sighash TYPE INPUT SPENT_OUTPUTS_HEX < transaction.bin` | Computes a v5 or v6 signature digest. Use decimal type 1, 2, 3, 129, 130, or 131 and a zero-based input index. Use `1 shielded` for a shielded signature. |
| `zeclever sighash-legacy BRANCH TYPE INPUT AMOUNT SCRIPT_CODE_HEX < transaction.bin` | Computes a pre-v5 signature digest. Supply the branch ID, hash type, amount in zatoshis, and zero-based input index in decimal. Supply the raw scriptCode without its length prefix. For a shielded signature use type 1, input `shielded`, amount 0, and an empty scriptCode. Pre-Overwinter uses branch 0. |
| `zeclever orchard-sigs SPENT_OUTPUTS_HEX < transaction.bin` | Verifies RedPallas spend authorization and binding signatures for the transaction's Orchard and Ironwood bundles. |
| `zeclever sapling-sigs HEIGHT SPENT_OUTPUTS_HEX < transaction.bin` | Checks Sapling field and point encodings and verifies RedJubjub spend authorization and binding signatures. The mainnet height selects the branch and signature encoding rules. |
| `zeclever groth16 < transaction.bin` | Verifies Sapling Spend and Output proofs and Groth16 Sprout JoinSplit proofs from the serialized transaction. |
| `zeclever header < header.bin` | Checks the header's canonical solution encoding, version, mainnet target limit, SHA-256d hash, and Equihash proof. |
| `zeclever headers [FIRST_HEIGHT] < headers.bin` | Checks concatenated 1,487-byte headers and their links and reports their cumulative work. With a height it also checks mainnet difficulty and median time once enough ancestors are present. Starting at zero pins the genesis hash. |
| `zeclever index-headers < genesis-and-headers.bin` | Validates headers from genesis, indexes branches in memory, and reports the candidate with the most cumulative work. Input must place each parent before its children. |
| `zeclever block [HISTORY_ROOT_HEX] < block.bin` | Checks header work, the transaction Merkle root, and the static signature-operation subtotal. Computes the auth-data root. With a supplied ZIP 221 history root it also checks the ZIP 244 header commitment. |
| `zeclever block-at HEIGHT [HISTORY_ROOT_HEX] < block.bin` | Adds height-dependent transaction rules, JoinSplit signature verification, and Sprout, Sapling, Orchard, and Ironwood proof verification. |
| `zeclever replay-accounting [JOURNAL] < mainnet-blocks.dat` | Checks transparent Script against resolved outputs, projects the UTXO set and fees, tracks all four shielded pools, and derives chain history commitments from consecutive mainnet blockfile records. Each record has four-byte mainnet magic, a four-byte little-endian length, and raw block bytes. An optional named journal lets later invocations continue at the next block. |
| `zeclever replay-forks JOURNAL < blocks.dat` | Imports mainnet blockfile records in parent-before-child order. The journal stores verified candidates and selects the tip with the most cumulative work. |
| `zeclever audit-forks JOURNAL` | Revalidates the committed archive and prints a deterministic ledger receipt and four section digests. Opens the journal read-only. |
| `zeclever sync-forks JOURNAL HOST PORT [BLOCK_LIMIT]` | Downloads and verifies blocks from one mainnet peer. Resumes from an existing fork journal and stops at the peer's tip or the optional import limit. |
| `zeclever serve-forks JOURNAL BIND_ADDRESS PORT` | Opens a verified fork journal snapshot and answers `getheaders`, `getblocks`, block `getdata`, and `ping`, one peer at a time. Port 0 chooses a free port. |
| `zeclever node JOURNAL BIND_ADDRESS PORT UPSTREAM UPSTREAM_PORT [UPSTREAM UPSTREAM_PORT ...]` | Follows up to 16 configured upstreams in order, one at a time, and serves the current verified archive to downstream peers. Port 0 chooses a free local port. |
| `zeclever fetch-headers HOST PORT COUNT > headers.bin` | Starts at the pinned mainnet genesis and streams checked headers beginning at height 1 from the given peer. |
| `zeclever fetch-block HOST PORT HASH_HEX > block.bin` | Requests one block and checks its header hash, proof of work, wire layout, and transaction commitment before writing it. |

Supply hashes and history roots in wire byte order. Status 1 reports a validation or peer error.
Status 2 reports invalid usage or an input error reported by the host.

For `sighash`, `orchard-sigs`, and modern `sapling-sigs`, supply the spent transparent outputs in input order, concatenating each
eight-byte little-endian amount, canonical CompactSize script length, and scriptPubKey. For a
coinbase or a transaction with no transparent inputs, supply `""`. Accounting replay constructs
this context from the UTXO view. A v4 Sapling shielded signature uses ZIP 243 and can take an
empty spent-output argument. [ZIP 243](https://zips.z.cash/zip-0243) · [ZIP 244](https://zips.z.cash/zip-0244) · [ZIP 229](https://zips.z.cash/zip-0229)

### Resume accounting replay

```sh
out/zeclever/zeclever replay-accounting chain < initial-blocks.dat
out/zeclever/zeclever replay-accounting chain < next-blocks.dat
out/zeclever/zeclever replay-accounting chain < /dev/null
```

The first input starts at genesis and each later input starts immediately after the saved tip.
The last command reports the saved projection. Journals use `NAME.zeclever-accounting.log`
and `NAME.zeclever-accounting.ptr` under the execution root. Use one writer per journal.
ZeClever validates each block before syncing it and advancing the commit pointer. On restart it
revalidates the committed prefix to rebuild the UTXO view, skips uncommitted tail bytes, and
rejects damaged committed records before importing more blocks. A restart currently replays
the entire prefix.

### Import, sync, and serve a fork archive

```sh
out/zeclever/zeclever replay-forks source < apps/zeclever/fixtures/replay-early.bin
out/zeclever/zeclever serve-forks source 127.0.0.1 28234
# From a separate terminal in the same directory
out/zeclever/zeclever sync-forks replica 127.0.0.1 28234 6
out/zeclever/zeclever sync-forks replica 127.0.0.1 28234
out/zeclever/zeclever replay-forks replica < /dev/null
```

The fork journal stores blocks under `NAME.zeclever-forks.log` and commits through
`NAME.zeclever-forks.ptr`. Give each journal one writer. Serve uses the snapshot
recovered at startup and prints its listening port on standard error. A fresh sync
requests genesis by hash. Later runs send a locator
derived from the saved canonical chain. Duplicate hashes retain their previously
validated bytes. Each new block is validated against its own parent. Higher cumulative
work takes effect after the journal commit. Equal work retains the earlier tip.

Startup revalidates the committed archive. The active ledger keeps an undo ring for up
to 128 blocks. If the fork point is in that window and the alternate parent is at most
128 archived blocks beyond the fork point, ZeClever rewinds the active suffix and
validates the alternate suffix in place. A losing or invalid candidate leaves the old
tip active after replaying the detached suffix. A winning branch becomes visible after
the journal commit. A deeper fork or unavailable undo falls back to rebuilding from
genesis in a separate ledger. The one-shot `sync-forks` command fetches and commits
one block at a time.

### Follow and serve in one process

```sh
out/zeclever/zeclever node replica 127.0.0.1 28235 127.0.0.1 28234 127.0.0.1 28236
```

The live node opens the journal once, listens for up to 16 inbound peers, and polls its
current upstream every two seconds when caught up. It moves to the next configured
upstream after a connection failure. With multiple upstreams, it also rotates an idle
connection after eight seconds without chain progress. Repeated idle rotations back off
to at most two minutes. Canonical progress resets the interval. A new candidate enters the header
index and becomes available to peers after the block is validated and its commit succeeds.
The node announces a newly selected tip to peers with an empty send queue. Inbound peers
can continue fetching committed blocks during an upstream disconnect. The event loop
handles partial reads and writes, and performs block validation and journal I/O synchronously.
Both serving modes answer `getblocks` with up to 500 canonical block hashes, starting
after the first matching canonical locator or after genesis when there is no match.
The stop hash is exclusive. When a peer requests the final block of a full batch, the
server follows the block with a one-item inventory announcing the current tip.
[zcashd peer behavior](https://github.com/zcash/zcash/blob/master/src/main.cpp)

During catch-up, the live node requests up to eight blocks together and sorts replies by
the requested header order. Straight-chain extensions become serveable after one commit
for the group. A rejected block in that group rolls back the staged ledger changes.
Fork candidates retain per-block publication. If a peer reports missing blocks, the node
commits any available contiguous prefix and retries with single-block requests. It also
backs off to single-block requests after an incomplete group disconnects or times out.
Batch limits are tracked per upstream and preserved across reconnects.
The live server puts up to 16 blocks and 4 MiB of block frames in a `getdata` reply. It
returns the remaining inventory entries in `notfound`.

### Header timestamps

New block imports and network downloads require a header timestamp at most two hours
ahead of the receiving node's local clock. A block becomes eligible once that window
opens. A peer response that fails this check can be retried later. It receives no
permanent invalid mark. When a header response ends in a future header, the live
follower can still download the preceding eligible prefix. The check assumes the host
supplies a usable Unix wall clock.
[Zcash protocol §7.5](https://zips.z.cash/protocol/protocol.pdf#blockheader)

Contextual validation separately checks median time past. Mainnet requires a timestamp
strictly greater than the prior median after genesis and at most 90 minutes ahead of
that median starting at height 2. Recovery and audit recheck the committed archive
using deterministic rules. Recovery relies on the wall-clock check performed at
admission. The standalone header and block inspectors also run without the local
clock. [Zakura contextual checks](https://github.com/zakura-core/zakura/blob/c572f8faf88e58dcaefd80ec8e4ed05f2d8643b6/crates/zakura-header-chain/src/validation/contextual/validate.rs)

Native tests replayed valid early mainnet blocks with a controlled host clock. The
same bytes were rejected at 7,201 seconds ahead and admitted at 7,200 seconds. The
tests also rewound the clock after a commit and recovered the identical ledger digest.

### Compare ledger state

```sh
out/zeclever/zeclever audit-forks replica
```

The audit replays the committed records and hashes the selected ledger. It streams
record encodings through SHA-256 and sorts map keys in memory alongside the
recovered ledger. Insertion order, hash-table seeds, and archive history
are outside the receipt. The audit is a conformance check and has a versioned encoding.

Each section hashes the ASCII domain `ZeClever/ledger-v1/NAME`, a zero byte, and its
records. Integers are unsigned and little-endian. A hash is its 32 wire-order bytes.

| Section | Fields in order |
|---|---|
| `transparent` | U64 count. Each record is the 36-byte outpoint, U64 value, U64 creation height, U8 coinbase flag, U64 script length, and script. Sort by the four U64 hash limbs in wire order, then the U32 output index, comparing each numerically. |
| `nullifiers` | U64 count, then U8 pool and hash per record. Sort by pool and four numeric U64 hash limbs. Pool IDs are 0 Sprout, 1 Sapling, 2 Orchard, 3 Ironwood. |
| `notes` | For each pool in ID order, U8 pool, root hash, frontier, and U64 anchor count. A frontier is U64 note count, U64 subtree-byte length, and subtree hashes in increasing level order. Anchors sort by the same hash-limb order. Each Sprout anchor also carries its frontier. |
| `chain` | U64 block count, tip hash, five U64 cumulative-work limbs, U128 cumulative fees, six U64 balances in the printed pool order, U64 fee reserve, and U64 difficulty-window length. Each window entry in height order has U32 time and four U64 target limbs. Then U64 history peak count and each peak's node and cached prefix in order. Each history node contains its hash, first and last points, four U64 work limbs, and three U64 transaction counts for Sapling, Orchard, and Ironwood. Each point contains U64 height, U32 time, U32 target bits, and the three shielded roots in that order. |

For work, targets, and fees, the least significant limb is serialized first. The
`ledger-v1` receipt hashes the ASCII string `ZeClever/ledger-v1`, a zero byte, and the
four section digests in table order. The Clever kernel checked the two-word comparison
used by the sort against packed integer ordering.

For mainnet blocks 0–91, the receipt is
`b6b36d7c94a1f23864a0fe645438c2b88f57b462a0fa7c30246742ddacfcacb3`.
ZeBend's Bend `blockdelta` and SQLite `Store.apply_window` on the same prefix produced
182 spendable outputs. Encoding those rows in the format above matched the
`transparent` digest. Zakura v1.7.0's `Block::zcash_deserialize` and `new_outputs`
gave the same output digest on the same prefix. The empty nullifier set and chain
context reconstructed from ZeBend's decoded headers and value totals also matched.
This prefix predates shielded transactions.
[ZeBend block extractor](https://github.com/betterclever/zebend/tree/5677b4e/node/bend)
· [Zakura transparent outputs](https://github.com/zakura-core/zakura/blob/c572f8faf88e58dcaefd80ec8e4ed05f2d8643b6/crates/zakura-chain/src/transparent/utxo.rs)

## Check the implementation

The tests are a second CleverLang entry point. On Linux:

```sh
CC=true .lake/build/bin/clever c apps/zeclever/tests.clv --exe -o out/zeclever/tests
cc -std=c11 -O2 -D_GNU_SOURCE -DCLEVER_CHECK_ASSUMES \
  out/zeclever/tests.c runtime/clever_rt.c -o out/zeclever/tests -pthread
out/zeclever/tests < apps/zeclever/fixtures/zip244.txt
out/zeclever/tests sighash-vectors < apps/zeclever/fixtures/zip244-sighash.txt
out/zeclever/tests legacy-sighash-vectors < apps/zeclever/fixtures/legacy-sighash.txt
out/zeclever/tests sprout-sighash-vectors < apps/zeclever/fixtures/sprout-sighash.txt
out/zeclever/tests joinsplit-vectors < apps/zeclever/fixtures/joinsplit-signatures.txt
out/zeclever/tests zip215-vectors < apps/zeclever/fixtures/zip215-small-order.txt
out/zeclever/tests redpallas-vectors < apps/zeclever/fixtures/redpallas.txt
out/zeclever/tests redjubjub-vectors < apps/zeclever/fixtures/redjubjub.txt
out/zeclever/tests sapling-vectors < apps/zeclever/fixtures/sapling-authorization.txt
out/zeclever/tests sprout-legacy < apps/zeclever/fixtures/sprout-legacy-transactions.txt
out/zeclever/tests halo2-transcript
out/zeclever/tests header-forks
out/zeclever/tests header-wall-time
out/zeclever/tests replay-forks < apps/zeclever/fixtures/replay-early.bin
out/zeclever/tests live-peer
out/zeclever/tests halo2-opening < apps/zeclever/fixtures/halo2-opening.bin
out/zeclever/tests orchard-halo2 < apps/zeclever/fixtures/orchard-halo2.bin
out/zeclever/tests groth16-transactions < apps/zeclever/fixtures/groth16-transactions.txt
out/zeclever/tests groth16-block < apps/zeclever/fixtures/groth16-block.hex
out/zeclever/tests groth16-fields < apps/zeclever/fixtures/groth16-fields.bin \
  | cmp - apps/zeclever/fixtures/groth16-fields.expect
out/zeclever/tests script-vectors < apps/zeclever/fixtures/script-vectors.txt
out/zeclever/tests genesis < apps/zeclever/fixtures/genesis.hex
```

The fixture keeps the raw transaction, txid, and authorization digest from all ten official
ZIP 244 vectors, three lines per vector. Tests also check every proper prefix of each fixture,
trailing bytes, CompactSize boundaries, BLAKE2b, and which v5/v6 fields affect each digest.
[Official fixture at the pinned revision](https://github.com/zcash/zcash-test-vectors/blob/78321beacb0e0477e33cd002b56585a107c2708c/test-vectors/json/zip_0244.json)

The historical signature path matched all 20 official ZIP 143 and ZIP 243 digest vectors and
all 500 zcashd digest vectors, including 244 pre-Overwinter cases. The bundled Sprout fixture
keeps a case for each conventional hash mode. Fixture digests use wire byte order, reversing
zcashd's displayed hashes.
[ZIP 143 vectors](https://github.com/zcash/zcash-test-vectors/blob/78321beacb0e0477e33cd002b56585a107c2708c/test-vectors/json/zip_0143.json)
· [ZIP 243 vectors](https://github.com/zcash/zcash-test-vectors/blob/78321beacb0e0477e33cd002b56585a107c2708c/test-vectors/json/zip_0243.json)
· [zcashd vectors](https://github.com/zcash/zcash/blob/558f686599586f55def3db86955d74d3be44605e/src/test/data/sighash.json)

The height-aware block path verified 20 JoinSplit signatures across 25 Zebra mainnet block
fixtures. The bundled signature test keeps real transactions from heights 347,499, 347,501,
419,201, and 903,000, plus a re-signed Sapling-format transaction for Canopy. It checks signature
mutations and wrong branches. Pre-Canopy verification follows the deployed zcashd verifier, which
reduces the Ed25519 challenge modulo the subgroup order and compares the canonical result to the
encoded signature point. Canopy activates ZIP 215's cofactored equation and permissive point
decoding. The torsion fixture checks 196 point pairs under both rules and checks rejection of
out-of-range scalars.
[Zebra block fixtures](https://github.com/ZcashFoundation/zebra/tree/f75e2a75e651e3d9ddd3a9704870a3d4fcde19fb/zebra-test/src/vectors)
· [Historical zcashd patches](https://github.com/zcash/zcash/tree/v4.1.1/depends/patches/libsodium)
· [ZIP 215](https://zips.z.cash/zip-0215)

Sapling verification uses cofactored RedJubjub with ZIP 216 nonce encoding rules. It derives
the binding key from the signed value balance and the difference of spend and output value
commitments. The native tests matched all 2,096 RedJubjub vectors generated by the ZeBend
oracle at seed 2026 and four additional encoding and identity cases. ZeClever verified 43
spend authorization signatures and 47 binding signatures from 27 v4, 16 v5, and four v6
mainnet transactions. Three of those v5 transactions use transparent prevouts fetched by
transaction hash. The bundled fixtures cover all three formats, signature mutations,
small-order ephemeral keys, and UTXO rollback when a binding signature fails.
[ZeBend signature oracle](https://github.com/betterclever/zebend/tree/5677b4e/zcash/sapling/oracle)
· [Zebra historical blocks](https://github.com/ZcashFoundation/zebra/tree/f75e2a75e651e3d9ddd3a9704870a3d4fcde19fb/zebra-test/src/vectors)
· [ZeBend modern transactions](https://github.com/betterclever/zebend/tree/5677b4e/zcash/tx/mainnet)
· [ZIP 216](https://zips.z.cash/zip-0216)

The Groth16 verifier reconstructs the public inputs from the description fields and checks
compressed proof coordinates, point-at-infinity encodings, prime-order subgroup membership,
and the pairing equation. Replay prepares each verification key once and checks the proofs
after the transaction Merkle root. A v5 block regression changes a proof sign bit while
preserving the transaction Merkle root and checks that the replay index rejects the block.
The bundled differential fixture contains 113 real proofs and 113 mutated copies.
The complete run covered 427 genuine proof records from two overlapping sets, comprising
361 distinct proofs across 159 transactions, and 427 mutations for each of the public-input
and raw-field formats. Clever matched all 1,708 reference verdicts and rejection stages.
The verifier also passed height-aware validation of 41 sampled mainnet blocks.
[ZeBend's Groth16 oracle](https://github.com/betterclever/zebend/tree/5677b4e/zcash/sapling/groth16/oracle)
· [Subgroup checks](https://eprint.iacr.org/2022/352)

The embedded verification keys are the Bellman prefixes of the official parameter files.
Each full file matched the BLAKE2b-512 digest pinned by `zcash_proofs` 0.31 before extraction.
Their prefix SHA-256 digests are `e0e847a3937ce78989e3416e908439a1d853287863645095d5e2bbadeeec9869`
for Sapling Spend, `d7a655f6f58745f17bf5344682d25d15967e39b575d072335e14ace0a871bd0c` for
Sapling Output, and `4f8894d5456596e912d8a55c138c155f338131ea4ec747847b5dd6dba5efabdc`
for Sprout. Verification assumes the published keys and the corresponding circuits and
trusted setups. [Parameter digests](https://docs.rs/zcash_proofs/0.31.0/src/zcash_proofs/lib.rs.html#50)

Historical Sprout v2 and v3 JoinSplits use BCTV14 (also called PHGR13). The verifier
reconstructs the nine 253-bit public inputs, decodes BN254 points with canonical
coordinates, checks G2 subgroup membership, and checks all five pairing equations
individually. Height-aware validation and replay run these checks after binding the body
to the block's transaction Merkle root. The embedded key comes from the official
`sprout-verifying.key` with the SHA-256 digest pinned by zcashd v2.0.7.
[Historical verifier](https://github.com/zcash/zcash/tree/v2.0.7/src/zcash)
· [Parameter digest](https://github.com/zcash/zcash/blob/v2.0.7/zcutil/fetch-params.sh)

The CleverLang fixture contains 15 authentic JoinSplits from mainnet heights 396,
347,499, 347,501 and 419,199, including the first mainnet JoinSplit. It flips a proof
point's sign in each equation, tampers with public inputs, and checks coordinate
and subgroup rejection. An independent py_ecc 8.0.0 run agreed on all 75 equations of
the authentic proofs. The Clever kernel checked `bn254_shift_limb_exact`, the widened
arithmetic identity used for each limb shift during Fq2 decoding. Consensus verification
assumes the published parameters. Formal verification of the entire pairing calculation and
its correspondence to the BCTV14 verifier remains open.
[Mainnet block fixtures](https://github.com/ZcashFoundation/zebra/tree/f75e2a75e651e3d9ddd3a9704870a3d4fcde19fb/zebra-test/src/vectors)

On one logical CPU of an AMD EPYC 9V74, the four full blocks above took a median
1.461 s with the shared Miller accumulator and four-bit final exponent windows.
The initial version took 1.822 s. Both used GCC 14 with `-O2`. The benchmark
alternated builds for seven measured runs after warmup. ZeBend at `5677b4e` and
Zakura at `c572f8f` omit BCTV14 verification, so these times compare ZeClever builds.
[ZeBend hook](https://github.com/betterclever/zebend/blob/5677b4ef34bd0f45a92c71e8b33ae9638b7e3186/zcash/consensus/gaps/sprout/hook.py)
· [Zakura verifier documentation](https://github.com/zakura-core/zakura/blob/c572f8faf88e58dcaefd80ec8e4ed05f2d8643b6/crates/zakura-consensus/src/lib.rs#L12)

The Orchard and Ironwood verifier reconstructs public rows from the transaction and
selects the pre-NU6.2, NU6.2, or NU6.3 verifying key by block height. It checks the
Pasta and Vesta encodings, derives the personalized BLAKE2b transcript, evaluates
the PLONK gates, permutation and lookups, folds queries by commitment and point set,
and checks the inner-product opening with the final Vesta multi-scalar equation.
The three keys share the compressed gate and query descriptions. Their distinct
transcript digests and commitments are pinned in the CleverLang source alongside
the deterministic Vesta parameters. Historical pre-NU6.2 proofs retain the reference
verifier's allowance for trailing bytes. Later proofs use the exact canonical length.
[Orchard reference implementation](https://github.com/betterclever/zebend/tree/5677b4ef34bd0f45a92c71e8b33ae9638b7e3186/zcash/halo2/oracle/vendor/orchard)

Set `ZECLEVER_HALO2_BATCH=1` to try batched verification for blocks admitted by
`zeclever node`. The default, startup recovery, and offline audit verify each
proof individually. The node also uses individual verification when `CLEVER_SEED`
is set, so the runtime's deterministic test RNG cannot select consensus batch
coefficients.

Set `CLEVER_THREADS=2`, `3`, or `4` for parallel Vesta calculations during live
block admission. This also works with individual proof verification. With no
explicit thread setting, the node uses the serial Halo 2 verifier. The fixed
generators are split into disjoint ranges. Variable-base sums with at least
256 terms assign disjoint scalar windows to workers. Each path recombines its
partial sums before the final identity check.
Parallel mode also decompresses the contiguous PLONK commitment and
inner-product opening point runs. Workers write disjoint cache records. The
transcript consumes them in wire order and rejects failed decompressions at the
corresponding read. The kernel-checked `orchard_plonk_points_fit` and
`halo2_opening_point_count_exact` laws cover the PLONK prefix bounds and opening
layout arithmetic. The `halo2_prefetched_point_span_safe` law checks the
absolute input spans and worker record bounds, including runs at a nonzero
offset.
Key loading also prepares a five-bit Vesta table for the ten instance
Lagrange bases and the blinding base. Each proof reuses one scratch buffer
across its actions. The kernel-checked `orchard_instance_words_fit` law covers
the source spans for the eleven bases.

Verification groups at most 16 Orchard and Ironwood equations within one block.
It first checks the ZIP 244 authorization commitment against the known history
root. Every proof still runs its own parsing, transcript, and PLONK checks. The
shared Vesta equation must pass before the ledger or journal can commit the
block. A final group of one uses the individual check.
The accumulator also shares repeated verifying-key commitments. It checks each
tagged point against the pinned key and sums its scalar by circuit era and key
slot. The kernel-checked `orchard_batch_key_slot_distinct` law establishes
the indexing bounds and prevents distinct slots or eras from aliasing.

The experimental batch mode assumes a secret 256-bit process key from the
native runtime's system entropy, BLAKE2b PRF security, and prime-order Vesta
group arithmetic. Keyed BLAKE2b binds the weights to the complete raw block and
to each proof's ordinal. The first equation in a group has coefficient one.
Each later coefficient lies in `[1, 2^192]`. In the ideal PRF model, a group
containing an invalid equation passes with probability at most `2^-192` for
one fixed input and group. The accepted LRAT certificate checks the bounded
batch window. The group arithmetic and probabilistic soundness argument still
require machine-checked proofs.

The opening regression matches the reference transcript and final equation. The
transaction fixture checks nine mainnet bundles, their ten-field public rows, and
mutations of the proof, era, and spend flag. The extended run accepted all 29
bundles from ZeBend's sample, rejected their 29 tampered copies, and passed ten
archived blocks with their supplied history roots.
The block checker rejected a proof sign change in the Ironwood block at height
3,528,076 while its transaction Merkle root still matched. Replay and the CLI
with a supplied history root now check the ZIP 244 authorizing-data commitment
before proof verification.
[ZeBend reference trace](https://github.com/betterclever/zebend/blob/5677b4ef34bd0f45a92c71e8b33ae9638b7e3186/zcash/halo2/vectors/orchard_verify.txt)
· [Mainnet transaction corpus](https://github.com/betterclever/zebend/tree/5677b4ef34bd0f45a92c71e8b33ae9638b7e3186/zcash/tx/mainnet)

Run the block batch regression with the 32-byte prior history root followed by
the raw block on standard input.

```sh
cat ../zebend/zcash/block/data/3528076.hist ../zebend/zcash/block/data/3528076.bin |
  out/zeclever/tests orchard-block-batch 3528076
```

The Script interpreter uses P2SH and CHECKLOCKTIMEVERIFY for mainnet replay. It evaluates
stack operations, conditionals, script numbers, five hash opcodes, CHECKSIG, and CHECKMULTISIG,
with the consensus limits on script length, pushes, stack size, and operation count. It uses
the earlier transaction's scriptPubKey and amount, the transaction's signing rules, and
CleverLang secp256k1. Replay enforces the 20,000 block signature-operation limit by adding
the P2SH redeem-script counts to the static transaction subtotal. It restores spent outputs
if authorization fails. The bundled test fixture contains 1,046 transaction-wrapped cases
from the zcash_script 0.6 suite.
[ZeBend's differential generator](https://github.com/betterclever/zebend/tree/5677b4ef34bd0f45a92c71e8b33ae9638b7e3186/zcash/transparent/fuzz)

The native runner agreed with zcash_script on 668,569 inputs across 335,046 records,
including the bundled suite and synthetic v4/v5 spends with randomized flags and mutations.
The generated run used 4,000 records per seed for seeds 1–50 and 101–125, 2,000 for seed 51,
and extended runs of 20,000 on seed 1 and 12,000 on seed 101. Seeds 101–125 used the generator's
`hard` mutation mode. The extended runs overlap their shorter runs, so the counts measure checked
input occurrences. Real-mainnet validation with resolved spent outputs has been checked on a
small separate fixture.

All 42 official ZIP 244 signature digests matched. In ZeBend's transaction corpus ZeClever
matched all 29 shielded signature digests and verified 86 Orchard spend signatures,
32 Ironwood spend signatures, and 29 binding signatures. The bundled samples exercise
positive verification and single-bit changes to spend and binding signatures. An accounting
test resolves a real spent output from a seeded view and checks rollback after signature failure.
[ZeBend transaction corpus](https://github.com/betterclever/zebend/tree/5677b4e/zcash/tx/mainnet)

The native executable was also compared against the txids in ZeBend's mainnet corpus at `5677b4e`.
It matched all nine v5 transactions and all twenty v6 transactions. On ZeBend's separate ten-block
corpus it matched the block hashes, transaction counts, Merkle roots, auth roots, and ZIP 244
commitments, including mixed v4/v5/v6 blocks.
[ZeBend corpus](https://github.com/betterclever/zebend/tree/5677b4e/zcash/tx/mainnet)
· [Block corpus](https://github.com/betterclever/zebend/tree/5677b4e/zcash/block/data)

The header pipeline checked heights 0–10 and a 480-header segment beginning at 3,522,061.
All 452 difficulty checks after that segment's 28-header warmup passed. Retarget tests also cover
the NU7 window and both damped timespan bounds. A loopback peer written in Clever verified the
version handshake and ping/pong, and served both header and block downloads. The fixture headers
and genesis block are from Zebra's mainnet test vectors.
[Zebra vectors](https://github.com/ZcashFoundation/zebra/tree/main/zebra-test/src/vectors)
· [ZeBend header segment](https://github.com/betterclever/zebend/tree/5677b4e/zcash/p2p/out)

The branch-aware header index matched the linear verifier's tip and chainwork on
the first 64 mainnet headers. The tests exercise duplicate and unknown-parent
headers, an equal-work tie, and a shorter branch with more work. The fork planner
returns the common ancestor, the number of blocks to disconnect, and the new headers
in connection order. The Clever kernel checked `chainwork_pair_order_exact` for
the limb comparison used in selecting a candidate.

The height-aware checker also passed all ten blocks in ZeBend's block corpus. The accounting
replay from genesis through height 10 produced 20 spendable outputs and zero fees. Tests exercise
same-block spends, rejection of a second spend, restoration of the prior UTXO view on failure,
and undo of a successful transition. The subsidy tests cover slow start, Blossom, the first
halvings, and NU7's spacing change. Replay enforces the pre-NU6 coinbase claim bound after
computing fees. [ZIP 218](https://zips.z.cash/zip-0218)

The native journal recovered six committed blocks after a truncated import and ignored a staged
uncommitted tail. Resuming with the remaining five blocks matched an uninterrupted replay. A
corrupted committed record was rejected with the journal bytes intact.
The extended local blockfile, `out/zeclever/early-64-blocks.dat`, replays genesis through
height 63 and ends with 126 spendable outputs and zero fees. Truncating the input partway
through block 32, resuming with blocks 32–63, and reopening the completed journal all
produced the uninterrupted result.

The fork archive matched the uninterrupted linear replay on the same 64 blocks,
including after reopening and resubmitting the entire stream. A later run extended
the comparison through height 91 using raw blocks from Blockchair and reached the
same tip and 182 spendable outputs in both paths. The bundled
`replay-early.bin` fixture contains mainnet blocks 0–11 in blockfile format. It checks
reverse application back to empty state, restoration of the difficulty ring, block
reapplication, and nine modeled write cutoffs across record and commit-pointer
publication. The same fixture exercises bounded staging, rejection, rollback after a
reported write failure, and retention of undo after a staged switch. The state checks
compare UTXOs, balances, fees, tip, and the complete difficulty ring against a fresh
archive replay. A separate native run killed the importer during an incomplete input
frame. Restart recovered the 40 committed blocks, and resuming reproduced the
uninterrupted archive. ZeBend's lab documents a real competing mainnet branch at height
3,532,945. ZeClever's block replay test currently covers one branch of real blocks.
A synthetic header fixture exercises competing branches.
[ZeBend reorg lab](https://github.com/betterclever/zebend/tree/5677b4e/node/fasttip/reorg)

The batch test rejects a malformed second block and checks that the first staged block
leaves no durable or indexed change. Seven simulated failures across append and commit
recover either six or twelve blocks. Successful batches produce the same journal bytes,
commit pointer, chainwork, and ledger as single-block commits. The reply collector test
delivers blocks out of order and checks duplicate rejection and missing inventory.

Two native ZeClever processes synced mainnet blocks 0–63 over loopback. A six-block
run followed by an unrestricted run matched the source archive summary. A third sync
at the same tip was a no-op. Direct downloads matched the exact genesis block and the
first 11 headers. A request for an unknown block returned `notfound`. The loopback
test used a fixed archival snapshot.

An inventory exchange against both serving modes returned all 91 post-genesis
hashes from the 92-block archive. It checked locator order, the exclusive stop,
silence at the tip, and exact block and header bytes from the same connection.

In the live test, a snapshot peer initially served six blocks and was then restarted
with 64 on the same port. Two continuously running ZeClever nodes followed in series.
They caught up to height 63, served the exact blocks and headers, and recovered the
same archive summary on restart. A peer stalled mid-frame while other peers fetched
blocks. The first follower also served its recovered tip while the upstream was offline.

A separate loopback test used two upstreams with six and 92 mainnet blocks. The
follower reached the same durable 92-block tip when the first source refused the
connection, dropped an established connection, or stayed connected at its stale tip.
It also preserved eight-block requests to the backup after the first source dropped
a batch. The Clever test checks round-robin order and wrap for all 16 supported list sizes.

```sh
.lake/build/bin/clever prove apps/zeclever/wire.clv -o out/zeclever/wire.proofs.json
.lake/build/bin/clever prove lib/crypto/bn254.clv -o out/zeclever/bn254.proofs.json
```

Look for `proven (clever kernel)` on `fit_span_sound`, `fit_span_complete`,
`compact_canonical_width`, `compact_canonical_unique`, and `compact_canonical_exists`.
These five laws cover all
fixed-width inputs to the parser's span predicate and CompactSize classification. In particular,
a permitted span ends within the input without wrapping, and a canonical CompactSize has its
specified width and a unique marker for every value. A successful tool exit by itself is insufficient
evidence that a required law was proved.

The Clever kernel also checked LRAT certificates for the Equihash index range, Merkle level
reduction, median-time arithmetic, money sum bounds, the NU7 budget sum, coinbase maturity, and
the six accepted signature hash type bytes. The Script operation-budget law proves that the
guard used for ordinary opcodes and CHECKMULTISIG agrees with widened addition for every
pair of 64-bit counts. The kernel also checked `jubjub_balance_magnitude_exact` for all
64-bit value-balance encodings, including the most negative signed value, and
`sapling_nullifier_split_exact` for the 254-bit boundary in the packed Sapling public inputs.
The `note_append_capacity_exact` law in `note-capacity.clv` checks that the guard used by
the incremental note trees agrees with widened append arithmetic for all 64-bit counts and
depths up to 32. The Orchard and Ironwood hash code uses the bit-packing functions checked by
`sinsemilla_word_matches_widened_shift` and `orchard_cross_child_word_exact`. These laws
cover 10-bit extraction across machine-word boundaries and the five bits from each child where
their encodings meet. These certificates can be replayed with `clever kernel check`.
The `history_equal_peaks_double_span` law checks that adjacent equal-sized ZIP 221 peaks
span twice as many leaves after a merge. It covers the arithmetic used to select peaks for
carry merges.
The `accounting_target_word_in_bounds` law checks the word-address calculation used
to save and restore each difficulty target in the accounting ring.
The `recent_undo_slots_distinct` law checks that any two distinct heights less than
128 blocks apart occupy different slots in the active undo ring.
The `follow_reply_slot_in_range` law checks the header offset used to match a block
reply to its request against the maximum header response size.
The `block_inventory_window_in_range` law checks that the `getblocks` window stays in
bounds and is capped at 500 entries for every valid starting offset.
The `upstream_rotation_in_range` law checks that rotation within a supported endpoint
list stays in bounds and advances to a different slot when another source exists.
The `future_time_admission_exact` law checks the local-clock rule against widened
arithmetic for every U32 header timestamp and U64 wall-clock second. The
`median_limit_no_wrap` law checks the active median-time-past window for every
timestamp and median in the wire range.
The `live_frame_chunk_advances_within_payload` law checks that a positive accepted read
moves the frame cursor forward and stays within the declared limit.

```sh
.lake/build/bin/clever kernel cnf apps/zeclever/live-peer.clv \
  live_frame_chunk_advances_within_payload -o out/zeclever/live-frame-chunk.cnf
cadical --lrat --no-binary out/zeclever/live-frame-chunk.cnf \
  out/zeclever/live-frame-chunk.lrat
.lake/build/bin/clever kernel check apps/zeclever/live-peer.clv \
  live_frame_chunk_advances_within_payload out/zeclever/live-frame-chunk.lrat
```

Crash-cutoff tests use `MemDisk`'s model of partial writes and atomic rename. Durability
on the native filesystem assumes successful file and directory syncs provide persistence,
rename atomically replaces the pointer, and a single writer controls each journal.
The local arithmetic certificates leave the consensus transition, filesystem implementation,
generated native program, and live networking outside their proof scope.

```sh
.lake/build/bin/clever kernel cnf apps/zeclever/script.clv script_operation_budget_exact \
  -o out/zeclever/script-operation-budget.cnf
cadical --lrat --no-binary out/zeclever/script-operation-budget.cnf \
  out/zeclever/script-operation-budget.lrat
.lake/build/bin/clever kernel check apps/zeclever/script.clv script_operation_budget_exact \
  out/zeclever/script-operation-budget.lrat
```

CaDiCaL reports UNSAT with exit status 20. The Clever kernel independently checks the certificate.

The same certificate workflow checks `orchard_halo2_proof_size_exact` in
`apps/zeclever/orchard-halo2-size.clv`. It proves that the implemented length
calculation agrees with widened arithmetic for every action count that fits
the transaction byte bound.

## Benchmarks

### Journal recovery

The record reader checks the size before allocation, then reads and checksums the
payload in reusable scratch storage. Straight-chain recovery uses the header result
from the full accounting transition to build the index. Competing branches still
validate their header context against their own ancestors.

On the same existing 92-block mainnet archive, median recovery time fell from 26.585 ms
to 17.613 ms across 21 alternating runs pinned to one CPU. The two builds produced
identical journals and commit pointers, and each recovered both builds' journals.

The CRC benchmark processes 256 MiB of deterministic bytes. On one CPU, five alternating
GCC `-O2` runs per implementation gave medians of 1.698 s for bitwise CRC and 0.603 s
for table CRC, a 2.81× speedup. The benchmark checks all 256 table entries against the
bitwise reference before timing. `log_crc_register_decomposition` is a kernel-checked
law for the reflected CRC byte step on every 32-bit register value.

```sh
CC=true .lake/build/bin/clever c apps/zeclever/journal-bench.clv \
  --exe -o out/zeclever/journal-bench
cc -std=c11 -O2 -D_GNU_SOURCE -DCLEVER_CHECK_ASSUMES \
  out/zeclever/journal-bench.c -o out/zeclever/journal-bench -pthread
out/zeclever/journal-bench check
out/zeclever/journal-bench bitwise
out/zeclever/journal-bench table
```

### Live catch-up batches

Both native builds synced the same 92 early mainnet blocks from the same loopback
snapshot peer into empty journals. Five trials per configuration alternated the
single-block and eight-block builds. Timing ran from process launch to visibility
of the final journal pointer. Each trial also fetched the final block and reopened
the journal to verify the result. The delay configuration added 10 ms per outbound
`getdata` message. Both proxy sockets used TCP_NODELAY.

| Configuration | Single-block median | Batched median | Speedup |
| --- | ---: | ---: | ---: |
| Loopback | 140.7 ms | 83.0 ms | 1.70× |
| With 10 ms per request | 1,095.8 ms | 179.9 ms | 6.09× |

The batch build used 13 `getdata` requests, down from 92. It also caught up when
the peer reversed block replies, reported missing inventory before the available
block, or disconnected on the first multi-block request. The reconnect case finished
with single-block requests. These measurements compare two ZeClever builds on a
short archival prefix.

### Orchard and Ironwood Halo 2

The warm benchmark verified 232 proofs per trial, using eight passes over the same
29 mainnet bundles and 118 actions per pass. Inputs were serialized proofs and
predecoded public rows. The timer started after reading inputs, preparing keys,
and one warmup pass. Processes ran on the same logical CPU of an AMD EPYC 9V74.
The native ZeClever build used GCC 14 `-O3 -march=native` and the prepared variant
used Clever's `--opt-off sched`. The Zakura comparison used the pinned
`zakura-orchard` 4.0.0 verifier, Rust release mode with `target-cpu=native`, and
one Rayon thread. The table shows medians of four rotated trials. Peak RSS
includes setup.

The CleverLang runner reads the shared workload with `bench-orchard-halo2`.
The local input is `out/zeclever/orchard-halo2-bench.bin` with SHA-256
`9c574f2953772089f7eb7a3bcbc37f6b39017101cb6fb84bea261794b4f22aab`.

| Runner | 232 proof verifications | Peak RSS |
| --- | ---: | ---: |
| ZeClever, initial variable-base verification | 6.608 s | 6,560 KiB |
| ZeClever, prepared Vesta generators and public-coordinate square roots | 4.876 s | 14,114 KiB |
| Zakura, single-proof verification | 3.042 s | 14,306 KiB |

The prepared ZeClever build reduced its own time by 26%. Zakura was 1.60× faster
in this single-proof test.
[Mainnet corpus and reference verdicts](https://github.com/betterclever/zebend/tree/5677b4ef34bd0f45a92c71e8b33ae9638b7e3186/zcash/halo2/verifier/data)

A subsequent run used the same 232-proof workload, one pinned logical CPU and
four rotated rounds. The CleverLang benchmark groups up to 16 proofs, gives each
equation a common weight across all its terms, and sums the weights for each
shared basis. Each batch evaluates the 2,048-generator MSM once. It continues to
decode points and run the transcript and PLONK checks for every proof. Before
timing, the benchmark verifies each input individually and checks batch rejection
after a public-input change.

| Runner | Median time | Proofs/s | Peak RSS |
| --- | ---: | ---: | ---: |
| ZeClever, single-proof verification | 4.779 s | 49 | 14,204 KiB |
| ZeClever, groups of up to 16 proofs | 1.898 s | 122 | 15,002 KiB |
| Zakura, single-proof verification | 2.960 s | 78 | 14,324 KiB |

The batch prototype is 2.52× faster than ZeClever's single-proof path on this
workload. Run it with `out/zeclever/tests bench-orchard-halo2-batch <
out/zeclever/orchard-halo2-bench.bin`. The benchmark and opt-in node mode use the
same equation accumulator. Whole-node comparisons against Zakura and ZeBend
remain open.

The block-validation benchmark includes header and transaction checks, the
authorization commitment, and all shielded proof checks. Median time per block
is based on four alternating trials of 16 validations each after warmup, pinned
to one logical CPU on the same AMD EPYC 9V74. The timed path stops before the
contextual ledger update and journal I/O.

| Mainnet height | Individual | Batched | Speedup |
| --- | ---: | ---: | ---: |
| 3,528,076 | 58.21 ms | 34.18 ms | 1.70× |
| 3,528,204 | 78.19 ms | 52.18 ms | 1.50× |

```sh
CC=true .lake/build/bin/clever c apps/zeclever/bench-block-halo2.clv --opt-off sched \
  --exe -o out/zeclever/bench-block-halo2
cc -std=c11 -O3 -march=native -D_GNU_SOURCE -DCLEVER_CHECK_ASSUMES \
  out/zeclever/bench-block-halo2.c runtime/clever_rt.c -o out/zeclever/bench-block-halo2 -pthread
cat ../zebend/zcash/block/data/3528076.hist ../zebend/zcash/block/data/3528076.bin |
  out/zeclever/bench-block-halo2 3528076 batch
```

The runner prints the elapsed nanoseconds for all 16 validations. Use `single`
in place of `batch` for individual verification.

The same 232-proof corpus also measures latency with parallel Vesta MSMs. Four
rotated trials used the native pthread runtime, with each verifier pinned to one
or four logical CPUs and its worker count set to match. The EPYC VM was shared
with a build pinned to a separate logical CPU.

| Verification mode | 1 worker | 4 workers |
| --- | ---: | ---: |
| ZeClever, individual proofs | 4.730 s | 3.088 s |
| ZeClever, groups of up to 16 proofs | 1.925 s | 1.572 s |
| Zakura, individual proofs | 3.013 s | 1.310 s |

Parallel MSM improved ZeClever's individual-proof throughput by 1.53× and
its batch throughput by 1.22×. Four-worker peak RSS was about 14.9 MiB for
individual proofs and 16.6 MiB for batches. The benchmark uses
`CLEVER_THREADS=4 out/zeclever/tests bench-orchard-halo2 4`, or
`bench-orchard-halo2-batch 4` for groups, with the same corpus on standard input.
The kernel checked that the 16 variable-base scalar windows are covered by
nonempty, contiguous worker ranges at all supported parallel widths. This
certificate covers the index partition.

Sharing the verifying-key commitments reduced the median one-core time on the
232-proof workload from 1.916 s to 1.829 s in four alternating trials. It removes
up to 1,100 repeated commitment terms across the 16- and 13-proof groups in
each pass through the corpus.

Prefetching PLONK commitments in parallel improved the four-worker proof-only
benchmark on the same 232-proof corpus. Four rotated trials on the EPYC gave
the following medians.

| Verification mode | Serial decompression | Parallel PLONK decompression |
| --- | ---: | ---: |
| Individual proofs with parallel MSM | 3.050 s | 2.730 s |
| Groups of up to 16 proofs with parallel MSM | 1.578 s | 1.223 s |

The speedups were 1.12× for individual proofs and 1.29× for batches. On the
separate matched 240-proof NU6.3 corpus, four workers took 1.434 s for ZeClever
and 0.363 s for the Zakura Common proof-only batch runner, using the same
16- and 4-bundle groups.

Adding parallel decompression for the 23 inner-product opening points reduced
the four-worker batch median from 1.180 s to 1.125 s in a new four-trial run on
the mixed-era corpus. Individual-proof medians were 2.520 s and 2.511 s. The
opening fixture checks byte-for-byte transcript equality and matches the
reference equation digest. It also checks rejection on a noncanonical final
scalar and on an invalid last point.

Preparing the instance commitment bases cut the one-worker MSM microbenchmark
from 3.510 s to 0.991 s. Each of five alternating trials evaluated the same
118 mainnet public-input rows 64 times and compared each affine result with
the generic MSM. The five-bit window was the fastest of the measured windows.
Its prepared table occupies 27,456 bytes, and setup was outside the timer.
The local sweep driver is `out/zeclever/halo2-batch-src/instance-sweep.clv`.
It reads `out/zeclever/orchard-instance-rows.bin`, which contains the little-endian
32-bit row count followed by ten canonical 32-byte field elements per row.
The file's SHA-256 is
`8a74212aa10dde6ec3bfb204c804b486d8ca0dea0aa7ed5ac379ed9e032d5ca9`.

In four rotated trials on the 232-proof workload with four workers, the
prepared table and reused scratch reduced the individual-proof median from
2.508 s to 2.085 s and the batch median from 1.098 s to 0.803 s.
Three trials of the individual-proof verifier with one worker gave medians of
4.703 s before and 4.396 s after.

A rerun of the archived-block benchmark included all changes since the
earlier block benchmark. Three alternating trials on one logical CPU gave
these per-block medians, measured through the proof checks.

| Mainnet height | Individual, earlier → current | Batch, earlier → current |
| --- | ---: | ---: |
| 3,528,076 | 63.20 → 55.01 ms | 31.75 → 27.97 ms |
| 3,528,204 | 79.49 → 74.89 ms | 51.59 → 44.19 ms |

The matched proof-only comparison used 20 post-NU6.3 bundles from the same
corpus, 12 passes per trial, and the same 16- and 4-bundle groups in each verifier.
The table reports four rotated trials on one logical CPU of the EPYC.
Inputs were prepared before timing. ZeBend's internal batch timer measures
verification after reading its per-bundle files and setting up the batch.

| Batch verifier | Median time for 240 proofs |
| --- | ---: |
| ZeClever | 2.152 s |
| ZeBend `5677b4e` perf3/v64 | 5.613 s |
| Zakura Common 4.0.0 proof-only batch | 0.793 s |

ZeClever was 2.61× faster than the measured ZeBend build. Zakura Common was
2.71× faster than ZeClever. The available Bend compiler at `7dadf86` built
perf3/v64. Building perf5 requires the fork that supplies `File.read_words`.
The external Zakura adapter feeds the crate's existing Halo 2 batch verifier
with the public instances and omits RedPallas checks, as do the other runners.
The local input is `out/zeclever/orchard-halo2-bench-nu63.bin` with SHA-256
`1b426fedaa106c1cf97c81f20cc6b24cd3dcdc785f2d6d22e2c6fcb0eb721d64`.
The external harness files are in `out/zeclever/halo2-external-comparison/`.
[ZeBend perf3/v64 runner](https://github.com/betterclever/zebend/blob/5677b4ef34bd0f45a92c71e8b33ae9638b7e3186/research/perf3/v64/batch_main.bend)

Four further rotated trials used four workers and the same 240 proofs and
group sizes. With parallel opening decompression, ZeClever took 1.262 s.
ZeBend perf3/v64 took 1.788 s and Zakura Common took 0.359 s.
After instance-table preparation, a new four-trial comparison gave 0.937 s
for ZeClever, 1.805 s for ZeBend perf3/v64, and 0.380 s for Zakura Common.

### Halo 2 batch stage measurements

On the 240-proof NU6.3 workload, the instrumented Zakura Common build took
384 ms with four workers. The medians were 106 ms for instance commitments,
100 ms for building and merging the weighted proof equations, and 171 ms for
the final check. Forcing just the equation stage onto one worker brought that
stage to 260 ms and the total to 544 ms. The final check still used four workers.
The comparison build uses the standard GLV backend with deferred arithmetic
and one combined MSM. The optional `orbits` prepared backend was disabled.
[Zakura batch verifier](https://docs.rs/crate/zakura-halo2-proofs/4.0.0/source/src/plonk/verifier/batch.rs)
· [Zakura final MSM](https://docs.rs/crate/zakura-halo2-proofs/4.0.0/source/src/poly/commitment/msm.rs)

After the transcript optimization, instrumented ZeClever with four workers
timed at 802 ms. It spent 565 ms building equations, including instance
commitments, and 233 ms merging them and checking the MSM. The stages use
different merge boundaries. ZeClever processes the proofs sequentially and
parallelizes individual kernels. The measurements put most of the difference
before the final MSM. The local instrumentation and logs are in
`out/zeclever/halo2-external-comparison/` and
`out/zeclever/halo2-{zakura,zeclever}-stage-attribution.txt`.

ZeClever now checkpoints its personalized BLAKE2b transcript after complete
nonfinal blocks. Each challenge finalizes a copy of the chaining state, so
earlier blocks are compressed once as the transcript grows. The checkpoint
assumes the caller only appends to the transcript. The kernel checked the
nonfinal block boundary, and test vectors compare checkpoint output with
one-shot hashing at and across 128-byte boundaries.
[Zakura transcript implementation](https://docs.rs/crate/zakura-halo2-proofs/4.0.0/source/src/transcript.rs)

For 232 mixed-era proofs and four workers, the checkpoint reduced the
individual-proof median from 2.130 s to 1.982 s and the batch median from
0.775 s to 0.710 s over four alternating trials. A separate same-input
four-worker run with 240 NU6.3 proofs gave 0.818 s for ZeClever and 0.371 s
for Zakura Common.

### Vesta decoding and compiled gate evaluation

Public Vesta point decoding uses a fixed exponentiation chain and a radix-256
subgroup lookup. CleverLang generates the lookup tables at compile time.
`vesta_sqrt_constants` checks the chain exponent, generator order, and the
inverse map over all 256 subgroup elements used by the hash. The decoder checks
the returned root by squaring, then applies the encoded sign. The transcript
tests compare against the previous Tonelli–Shanks implementation on arbitrary
field elements, squares, and nonsquares, and check non-canonical and opposite-sign
encodings.

The verifier uses straight-line field operations generated from the pinned
Orchard gate and lookup bytecode. The generator interns identical expressions
and hoists 254 fixed-only operations into a cache computed once per proof.
The transcript tests compare every generated gate and lookup value with the
stack interpreter across multiple actions and fixed-evaluation sets.

Regenerate the evaluator with the CleverLang generator and format the output.

```sh
mkdir -p out/zeclever
.lake/build/bin/clever c apps/zeclever/generate-halo2-gates.clv --exe \
  -o out/zeclever/generate-halo2-gates
out/zeclever/generate-halo2-gates > out/zeclever/orchard-halo2-compiled.clv
.lake/build/bin/clever fmt out/zeclever/orchard-halo2-compiled.clv
cp out/zeclever/orchard-halo2-compiled.clv apps/zeclever/orchard-halo2-compiled.clv
```

In six rotated four-worker trials on 240 NU6.3 proofs, the original
whole-proof benchmark took 657 ms. With the new square root it took 566 ms,
and with compiled gate evaluation as well it took 491 ms. Zakura Common took
371 ms. ZeClever's equation stage went from 351 ms to 208 ms. The mixed-era
232-proof workload went from 475 ms to 370 ms with both changes.

On nine archived blocks with identical prepared public rows, the current
node-style batch path improved by 17% to 28%, with a median reduction of 21%.
The single-mode changes on individual blocks varied. The proof, block and
raw-block timing tables are in `out/zeclever/halo2-tuning/report.md`.

The public square-root chain now uses a fused square and Montgomery reduction,
with loose intermediates bounded by R/2. The isolated square root improved
from 10.30 µs to 9.22 µs. Whole-verifier results varied by workload. The
synthetic, archived-block and MSM scheduling comparisons are recorded in
`out/zeclever/halo2-msm-climb/report.md`.

### Whole-proof scheduling experiment

The CleverLang benchmark estimates each proof's cost from its action count,
assigns the largest proofs to the least-loaded lane, and builds the equations
on four workers. Each worker adds its weighted coefficients for shared
generators, era-specific key commitments, and the two fixed opening points.
It returns one coefficient vector plus its variable-base terms. The parent
adds the vectors and runs the existing final check. The synchronous node
uses the same accumulator and folds each weighted equation as it is produced.
It keeps one proof equation in memory at a time and builds them serially.
Each benchmark invocation verifies the proofs individually, accepts a batch,
and rejects the same batch with one changed public input before timing.

The table gives the medians across four rotated trials on CPUs 1–4.

| Four-worker workload | Existing scheduler | Whole proofs | Whole proofs with local sums | Zakura Common |
| --- | ---: | ---: | ---: | ---: |
| 240 NU6.3 proofs | 813 ms | 676 ms | 620 ms | 355 ms |
| 232 mixed-era proofs | 700 ms | 526 ms | 499 ms | |

A rerun after rebuilding the benchmark measured 831 ms for the existing scheduler,
645 ms for whole proofs, 630 ms with local sums, and 370 ms for Zakura Common
on NU6.3. On mixed proofs it measured 711 ms, 489 ms, and 512 ms, respectively.
The local sums improved NU6.3 in both comparisons. Mixed-era timing varied
enough that the ordering of the two worker approaches reversed across runs.

The NU6.3 run with local sums spent 319 ms on equation assembly and handoff
and 298 ms merging and checking the MSM. A separate eight-pair rerun compared
the final kernels with the same worker code. Two MSMs with prepared fixed
bases took 619 ms end to end and 292 ms for merge and check. A single eight-bit
variable-base MSM took 644 ms and 313 ms respectively. The benchmark retains
the prepared fixed-base path. Results and the combined-MSM experiment are in
`out/zeclever/halo2-proof-workers-merged-benchmark.txt`,
`out/zeclever/halo2-proof-workers-final-benchmark.txt`, and
`out/zeclever/halo2-joint-experiment/`.

The current prototype lends one accumulator record exclusively to each task
and gets it back when the scope joins. It passes the existing buffer handles
in place and skips flattening the accumulator into words. The workers allocate
their coefficient buffers in both variants. Six rotated four-worker trials
measured 627 ms for the packed version and 615 ms for the scoped handoff on the
240 NU6.3 proofs. Zakura Common took 343 ms. On the 232 mixed-era proofs the
corresponding ZeClever medians were 449 ms and 446 ms. The observed differences
were small compared with the variation between runs.
The raw runs are in `out/zeclever/halo2-proof-workers-loans-benchmark.txt`.

The Clever kernel checked that marking a scheduled proof preserves the other
bits (`proof_worker_schedule_exact`), and that era-specific coefficients occupy
slots between the generators and the final two points
(`orchard_batch_fixed_slot_disjoint`). These laws cover scheduling and indexing
arithmetic.

```sh
CC=true .lake/build/bin/clever c apps/zeclever/bench-halo2-proof-workers.clv \
  --opt-off sched --exe -o out/zeclever/halo2-bench-proof-workers
cc -std=c11 -O3 -march=native -D_GNU_SOURCE -DCLEVER_CHECK_ASSUMES \
  out/zeclever/halo2-bench-proof-workers.c runtime/clever_rt.c \
  -o out/zeclever/halo2-bench-proof-workers -pthread
CLEVER_THREADS=4 taskset -c 1-4 out/zeclever/halo2-bench-proof-workers \
  < out/zeclever/orchard-halo2-bench-nu63.bin
```

The separate Pasta benchmark on the EPYC VM measured the arithmetic without
the proof verifier. Over seven alternating one-worker samples, the 2,048-term
Vesta MSM took 8.54 ms for Clever's generic path and 11.71 ms for Zakura's
generic path. The prepared paths took 6.81 and 7.30 ms respectively.
Fq multiply latency was 19.08 ns for Clever and 26.04 ns for Zakura. For four
independent multiply chains it was 18.22 and 16.28 ns per operation. These
x86-64 results use Zakura's x86-64 build. The near-assembly comparisons on the
Apple host are recorded separately.
[Pasta benchmark](../../bench/crypto/pasta/bench.py) · [Apple host results](../../docs/perf/VESTA-GAP.md)

In a separate process-per-bundle test on one logical CPU, the prepared ZeClever
runner took 2.774 s for 29 bundles and ZeBend took 15.160 s, a 5.47× difference.
These are medians of three alternating trials. The timings include startup,
key or generator preparation, and reading each bundle. ZeBend used the three
era-specific native bundle drivers built with LLVM `-O2 -march=native`. ZeClever
used GCC `-O2 -march=native`. Both returned an accepting verdict on every bundle.
[ZeBend bundle drivers](https://github.com/betterclever/zebend/tree/5677b4ef34bd0f45a92c71e8b33ae9638b7e3186/zcash/halo2/verifier)

### Equihash

The verifier shares the first BLAKE2b block across all Equihash leaves and finalizes four
independent leaves per SIMD operation. The tests cross-check the four-lane primitive against
scalar BLAKE2b. On an AMD EPYC 9V74, seven alternating single-threaded rounds on ZeBend's
same 480 valid headers gave medians of 15.28 ms for ZeClever and 37.87 ms for
`zakura-equihash` 4.0.0 via ZeBend's pinned Cargo harness. ZeClever used GCC
`-O3 -march=native`; the Rust harness used its release profile with
`-C target-cpu=native`. Both timed Equihash verification. The ratio is **2.48×** for
this corpus and machine.
[Zakura harness](https://github.com/betterclever/zebend/tree/5677b4e/research/bench/zakura-common/equihash)

### Transparent Script

The matched corpus keeps the records with mainnet flags 513 from the 20,000-record seed 1
run and the 12,000-record hard seed 101 run above. It contains 19,143 v4/v5 records and
38,290 inputs. Each verifier matched every reference verdict.

Both processes ran on the same logical CPU on an AMD EPYC 9V74. Six timed rounds followed
one warmup, alternating order. The timings include fixture parsing, verification, and
writing verdicts to the null device. ZeClever used GCC `-O3 -march=native` with checked
compiler assumptions. The Zakura v1.7.0 harness used the pinned Cargo release profile,
`-C target-cpu=native`, and one Rayon worker.

| Runner | Median elapsed | Median peak RSS |
|---|---:|---:|
| ZeClever | 1.705 s | 7,800 KiB |
| Zakura v1.7.0 | 0.687 s | 19,396 KiB |

Zakura completed the workload 2.48× faster. ZeClever's streaming runner used about 60%
less peak RSS. Zakura's harness loads the file into memory and retains the verdicts for
output. Use `out/zeclever/tests script-ztv < corpus.ztv` for the CleverLang runner.
[Zakura harness](https://github.com/betterclever/zebend/tree/5677b4e/research/bench/zakura-common/transparent)
· [Zakura v1.7.0](https://github.com/zakura-core/zakura/tree/c572f8faf88e58dcaefd80ec8e4ed05f2d8643b6)

### RedJubjub

The Sapling benchmark repeats the 90 real entries in
`apps/zeclever/fixtures/redjubjub-mainnet.bin` 64 times. The first four bytes are the
little-endian record count. Repeat the bytes after that count and set the new count to
5,760. Both runners verified every valid entry and agreed on a separate 180-entry
test alternating genuine signatures with one-bit scalar mutations.

| Runner | Median elapsed | Signatures per second |
|---|---:|---:|
| ZeClever before specialized doubling and cached addition | 2.128 s | 2,707 |
| ZeClever | 1.499 s | 3,842 |
| Zakura Common `zakura-redjubjub` 4.0.0 | 2.336 s | 2,466 |

Six alternating timed rounds followed one warmup on the same logical CPU on an AMD EPYC
9V74. The measurements include binary input parsing, single-signature verification,
binding-key calculation, and writing verdicts to the null device. ZeClever used GCC
`-O3 -march=native` with checked compiler assumptions. The Zakura harness used its
pinned release profile with `-C target-cpu=native` and one Rayon worker. ZeClever was
**1.56× faster** on this single-signature workload. Run the same chunk through
`out/zeclever/tests redjubjub-chunk < chunk.bin` and `redjubjub-zakura verdicts chunk.bin`.
[Zakura harness](https://github.com/betterclever/zebend/tree/5677b4e/research/bench/zakura-common/redjubjub)

### Groth16

The benchmark repeats the 113 real entries in
`apps/zeclever/fixtures/groth16-records.bin` twelve times for 1,356 individual proofs.
Every runner accepted all entries. Six alternating timed rounds followed one warmup
on the same logical CPU on an AMD EPYC 9V74. Timings include input parsing, key
preparation, verification, and writing verdicts to the null device. ZeClever used
GCC `-O3 -march=native` with checked compiler assumptions. The Zakura harness used
its pinned release profile with `-C target-cpu=native` and one Rayon worker.

| Runner | Median elapsed | Proofs per second |
|---|---:|---:|
| ZeClever with independent Miller loops and full-order subgroup multiplication | 8.178 s | 166 |
| ZeClever with prepared G2 lines, shared Miller squares, and endomorphism subgroup checks | 4.548 s | 298 |
| Zakura Common `zakura-bellman` 4.0.0 | 4.108 s | 330 |

The optimization improved ZeClever's throughput **1.80×**. Zakura completed this
individual-proof workload **1.11× faster**. Run the same records through
`out/zeclever/tests groth16-records < records.bin` and
`groth16-zakura verdicts records.bin`.
[Zakura harness](https://github.com/betterclever/zebend/tree/5677b4e/research/bench/zakura-common/groth16)

### Sapling Merkle hashing

Both runners verified the same 1,000 Sapling Merkle vectors repeated 20 times, including
hex decoding and comparison to the expected outputs. Each ran on the same logical CPU on an
AMD EPYC 9V74. The timings are medians of nine runs in rotating order after warmup. The
native Clever build used GCC `-O3 -march=native`. The reference used release Rust with
`-C target-cpu=native` and called `zakura-sapling-crypto` 4.0.0's `merkle_hash`.

| Runner | Median elapsed | Hashes per second |
| --- | ---: | ---: |
| ZeClever, individual digits | 1.070 s | 18,685 |
| ZeClever, paired digits | 0.563 s | 35,530 |
| Zakura Sapling crypto | 1.109 s | 18,029 |

Pairing digits increased ZeClever throughput **1.90×**. ZeClever completed this workload
**1.97× faster** than the Zakura reference. In a separate seven-run sample, median observed
Linux `VmHWM` was 2,144 KiB for the paired ZeClever runner and 8,808 KiB for the Zakura runner.
[Zakura Sapling reference](https://docs.rs/zakura-sapling-crypto/4.0.0/sapling_crypto/fn.merkle_hash.html)

### Sapling incremental frontier

The benchmark repeated the fixture's 1,472 commitments 100 times in their original order.
Each runner appended the resulting 147,200 leaves to an empty tree and matched the final root
`2f66c08b13f45cd1d8e402c2e72fc236a061317e1674eceb641dd4b29db81307`. These are median
end-to-end times for five runs in rotating order after warmup on the same logical CPU.

| Runner | Median elapsed | Leaves per second | Observed peak RSS |
| --- | ---: | ---: | ---: |
| ZeClever | 4.065 s | 36,213 | 2,212 KiB |
| ZeBend `5677b4e` | 9.704 s | 15,170 | 122,864 KiB |
| Zakura Common | 7.813 s | 18,840 | 8,816 KiB |

ZeClever was **2.39× faster** than ZeBend and **1.92× faster** than Zakura Common on this
frontier workload. ZeClever used GCC 14.2 and ZeBend used Clang 22.1.4, both with
`-O3 -march=native`. ZeBend ran its `tree_main f` command using the Bend compiler at
`7dadf86`. The Rust runner used `incrementalmerkletree` 0.8.2 with the
`zakura-sapling-crypto` 4.0.0 node type in release mode with `-C target-cpu=native`.
Peak RSS is Linux `VmHWM` from one separate run per executable and includes the input
handling in each runner. ZeBend loads the input into a list, while ZeClever and the Rust
runner read commitments through buffered streams.
ZeBend's separately published frontier run covers 1,170,431 mainnet commitments.
[ZeBend frontier runner](https://github.com/betterclever/zebend/blob/5677b4e/zcash/sapling/tree/tree_main.bend)
· [Bend compiler](https://github.com/betterclever/bend/tree/7dadf868554bc7d1fe0e413567d33af89c53d0a0)

### Ironwood incremental frontier

The three runners streamed or loaded the same first 4,644 Ironwood commitments and
confirmed the archived root at height 3,429,142. Timings are end-to-end medians of five
rotating, warmed runs on one logical CPU of the same AMD EPYC 9V74. Peak RSS is Linux
`VmHWM` sampled in one separate run per executable.

| Runner | Median elapsed | Observed peak RSS |
| --- | ---: | ---: |
| ZeClever | 0.181 s | 1,684 KiB |
| ZeBend `5677b4e` | 2.969 s | 5,868 KiB |
| Zakura weighted evaluator | 0.118 s | 5,708 KiB |

ZeClever was **16.4× faster** than ZeBend on this workload. Zakura's weighted evaluator
finished **1.53× faster** than ZeClever. ZeClever used GCC 14.2 and ZeBend used Clang 22.1.4
from Bend compiler output at `7dadf86`, both with `-O3 -march=native`. The ZeBend executable
used its existing sequential frontier code with the fixture's count and root compiled in.
The Rust comparison used `incrementalmerkletree` 0.9.0 and
`zakura-sinsemilla` 4.0.0's weighted hash, with `-C target-cpu=native`. Zakura's evaluator
relies on a discrete-log assumption to skip Sinsemilla's exceptional-addition checks.
ZeClever evaluates both checks on every round. ZeBend's published Ironwood run covers
838,662 mainnet commitments.
[ZeBend Ironwood replay](https://github.com/betterclever/zebend/tree/5677b4e/zcash/state)
· [Zakura weighted evaluator](https://docs.rs/zakura-sinsemilla/4.0.0/sinsemilla/weighted/index.html)

## Verification boundary

The accounting replay rebuilds an in-memory UTXO projection from its durable block journal. It
checks transaction money and fee rules, coinbase maturity and shielding, basic subsidy bounds,
transparent Script, Sprout JoinSplit, Sapling, Orchard, and Ironwood signatures, and BCTV14, Groth16, and Halo 2
proofs. Replay tracks each pool's spent nullifiers and note commitment tree. Sapling, Orchard,
and Ironwood require an anchor from an earlier block in the same pool. Sprout also allows
interstitial anchors within the same JoinSplit transaction. From Sapling activation to
Heartwood activation replay checks the final Sapling root against the block header. Failed
blocks restore the prior frontiers and remove the nullifiers introduced by the failed block.
Height-aware block validation checks canonical Pallas anchor, nullifier, and commitment
encodings and the nonidentity ephemeral key encoding in Orchard and Ironwood bundles.

The `shielded-state` fixture exercises Sprout at heights 395 and 396 and Sapling at heights
419,200 through 419,202. The Sapling sequence omits Sprout-only transactions whose anchors
depend on the intervening history. Synthetic cases cover interstitial anchor scope, duplicate
nullifiers, independent Orchard and Ironwood nullifier sets, and undo. The
`sapling-merkle` fixture checks Pedersen hashing at all 32 tree levels against Sapling reference
outputs. The `sapling-frontier` fixture covers all 1,472 commitments from compact blocks at
heights 419,200 through 423,999. It checks seven roots from the archive's `GetTreeState` at heights
419,200, 419,201, 419,202, 420,000, 421,000, 422,000, and 423,999. The fixture stores the segment
count as a little-endian u32 followed by each segment's leaf count, commitments in wire order,
and 32-byte final root. A separate reference replay also matched all seven roots.
[Zebra mainnet vectors](https://github.com/ZcashFoundation/zebra/tree/f75e2a75e651e3d9ddd3a9704870a3d4fcde19fb/zebra-test/src/vectors)
· [ZeBend's Sapling oracle](https://github.com/betterclever/zebend/tree/5677b4e/zcash/sapling/oracle)
· [Lightwallet archive](https://zec.rocks)

Orchard and Ironwood share the same depth-32 Sinsemilla hash and maintain independent
frontiers and anchor sets. The hash performs both incomplete additions per word and maps
either exceptional sum to zero as required by consensus. The implementation uses pinned
affine generators. All 1,025 coordinate pairs match both the `sinsemilla` 0.2.0 reference and
ZeBend's constants. The bundled hash fixture covers all 32 empty-root transitions and 32
additional vectors. The extended run matched all 1,056 reference cases.
[Orchard reference tree](https://docs.rs/orchard/0.16.0/orchard/tree/index.html)
· [ZeBend generator table](https://github.com/betterclever/zebend/blob/5677b4e/zcash/state/consts.bend)

The two action-pool frontier fixtures use the same encoding as the Sapling fixture. They
contain every commitment in the first 1,000 compact blocks of each pool, beginning at
heights 1,687,104 and 3,428,143 respectively. ZeClever and the independent Orchard reference
matched five archived roots per pool after appending 61 Orchard and 4,644 Ironwood commitments.
Synthetic replay checks reject unknown, cross-pool, and same-block anchors, restore both
frontiers after a failed block, and keep the dummy side of each action in the proper pool.
[Lightwallet archive](https://zec.rocks)

The extended Ironwood run reconstructed all **887,110** commitments from activation through
height **3,529,000** and matched eight archived roots. That includes all six published
ZeBend checkpoints and extends 732 blocks past the last one. At height 3,529,000 the root was
`1a9f992ecfdaa90601f6cac7f2ef79994c9f732bfbd248dae20f1a509cdabb22`.
The local fixture `out/zeclever/ironwood-mainnet-3428143-3529000.bin` uses the same segment
format and has SHA-256 `12b9c217ee5fd6fc886ba0cd619c50cc791739744fd66d5173bc832c9c5c43f4`.
[ZeBend checkpoints](https://github.com/betterclever/zebend/blob/5677b4e/zcash/state/checkpoints.bend)

```sh
out/zeclever/tests sapling-merkle < apps/zeclever/fixtures/sapling-merkle.txt
out/zeclever/tests sapling-frontier < apps/zeclever/fixtures/sapling-frontier.bin
out/zeclever/tests orchard-merkle < apps/zeclever/fixtures/orchard-merkle.txt
out/zeclever/tests orchard-frontier < apps/zeclever/fixtures/orchard-frontier.bin
out/zeclever/tests orchard-frontier < apps/zeclever/fixtures/ironwood-frontier.bin
out/zeclever/tests shielded-state < apps/zeclever/fixtures/shielded-blocks.txt
```

### Sapling coinbase note recovery

Height-aware validation recovers every Sapling coinbase output from Heartwood onward
with an all-zero outgoing viewing key. It authenticates both ciphertexts, verifies the
recipient encoding and diversifier, and recomputes the note commitment. Canopy requires
plaintext lead byte `0x02` and checks that the note seed derives the published ephemeral key.
Heartwood through the last pre-Canopy block requires `0x01`.
[ZIP 212](https://zips.z.cash/zip-0212#consensus-rule-change-for-coinbase-transactions)

The recovery fixture contains three archived outputs from mainnet at heights 949,496, 975,066,
and 982,681, followed by two independently generated post-Canopy outputs. The last authenticates
under the zero key and carries a different note's commitment. The CleverLang test also checks
wrong-version rejection and mutations of both ciphertext tags.
[Archived mainnet vectors](https://github.com/zakura-core/zakura/tree/v1.7.0/crates/zakura-test/src/vectors)
· [Sapling reference implementation](https://docs.rs/zakura-sapling-crypto/4.0.0/sapling_crypto/note_encryption/index.html)

```sh
out/zeclever/tests sapling-coinbase-recovery < apps/zeclever/fixtures/sapling-coinbase-recovery.bin
```

### ZIP 221 chain history

Replay builds an epoch-local Merkle mountain range from each verified block hash,
timestamp, compact target, work, shielded note roots, and per-pool transaction counts.
It checks Heartwood's reserved zero field, then checks the prior history root through
Canopy and the ZIP 244 history and authorization commitment from NU5 onward. An
activation block commits to the preceding epoch before becoming the first leaf of
the new epoch. Replay stores the peaks and a cached left fold for each prefix. Restart
reconstructs the same history from the journal's raw blocks.
[ZIP 221](https://zips.z.cash/zip-0221) · [ZIP 244](https://zips.z.cash/zip-0244)

The differential fixture compares ZIP 221 V1, V2, and V3 with the Zakura MMR library
on 325 synthetic records. It checks the root after every append, the preceding-epoch
commitment on upgrade boundaries, and rejection of altered commitments and repeated leaves.
The mainnet fixture checks the first consecutive pair at each of the eight activations
from Heartwood through NU7. It verifies both block bodies and derives the first block's
history leaf using that block's archived note roots. The following header checks that
leaf, including authorization data from the following block from NU5 onward.
[Zakura reference](https://github.com/zakura-core/zakura/tree/c572f8faf88e58dcaefd80ec8e4ed05f2d8643b6/crates/zakura-mmr-tree)
· [Mainnet archive](https://blockchair.com/zcash) · [Lightwallet archive](https://zec.rocks)

```sh
out/zeclever/tests history-forest < apps/zeclever/fixtures/history-forest.bin
out/zeclever/tests history-activations < apps/zeclever/fixtures/history-activations.bin
```

The work calculation skips the first zero quotient bits of the long division. An extended
run matched the reference on 1,024 valid compact targets spanning exponents 1–32.

The benchmark streamed 50,000 synthetic NU6.3 leaves and compared every derived root and
each available header commitment. Medians are from nine rotating runs after warmup on the
same logical CPU. The native ZeClever build used GCC `-O3 -march=native`. The Rust runner
used the Zakura MMR library, retaining and reloading only serialized peaks as Zakura's chain
wrapper does, with `-C target-cpu=native`.

| Runner | Median elapsed |
| --- | ---: |
| ZeClever, original division | 0.176 s |
| ZeClever, skipping leading zero quotient bits | 0.167 s |
| Zakura MMR library with peak pruning | 0.771 s |

ZeClever finished **4.63× faster** than the Zakura reference runner. In a separate single-run
memory sample, observed peak RSS was 1,556 KiB for ZeClever and 1,400 KiB for the Zakura runner.
The local input is `out/zeclever/history-bench-50000.bin` with SHA-256
`d0a05662b9830cfbb38d53203c0cd5fb35ed0a3eeea79a03e2423f1e5e17a438`.

### Issuance and chain value pools

Height-aware block validation checks the mainnet Founders’ Reward, the three Canopy
funding streams, and the later FPF grants stream. It matches exact amounts and
canonical recipient scripts. The NU6.1 activation block must contain ten distinct
lockbox payout outputs. The FPF recipient rotates to P2PKH at height 3,612,390, and
the streams end at the third halving at height 6,132,390.

Replay derives miner fees after resolving the inputs. It enforces the pre-NU6 coinbase
upper bound and the exact claim from NU6 onward, including deferred pool deposits and
disbursements. From NU7 it credits the fee reserve with the rounded share of aggregate
fees and calculates reissuance from the parent reserve beginning at height 8,939,664.
The NU7 reserve seed and reissuance height are pinned to the published mainnet constants.
[ZIP 214](https://zips.z.cash/zip-0214) · [ZIP 236](https://zips.z.cash/zip-0236)
· [ZIP 259](https://zips.z.cash/zip-0259) · [ZIP 271](https://zips.z.cash/zip-0271)

Replay rejects a block that would leave any pool or the fee reserve below zero.
The transparent total follows the spendable UTXO view. Monetary state advances only
after the block succeeds and is derived again when the journal opens. The CLI prints
`pool-balances` in transparent, Sprout, Sapling, Orchard, Ironwood, deferred order,
followed by a separate `nsm` line. Values are in zatoshis.

The Clever kernel checked `pool_credit_bounds_exact` and `pool_debit_bounds_exact`
against widened arithmetic. The fixture checks 100 archived coinbases, covering all
48 Founders’ recipients and 48 Canopy funding periods. It also checks the exact miner
claims at four modern activations with archived aggregate fees. Synthetic cases
exercise the future grant rotation and stream end, distinct lockbox outputs,
individual pool underflows, and NSM credit and reissuance.
[Blockchair archive](https://blockchair.com/zcash)

```sh
out/zeclever/tests issuance < apps/zeclever/fixtures/issuance.bin
```

Full-chain consensus conformance remains to be established by a genesis-to-tip replay.
The live path has loopback evidence for following and serving. Remaining work includes
Orchard and Ironwood coinbase note recovery, mainnet-scale durable indexing, recovery
from a real competing-branch switch, and public mainnet operation. Current proofs cover
local properties. Full refinement proofs against the consensus specification and running
executable remain open.
