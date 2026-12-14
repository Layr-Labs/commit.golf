# Upstream reuse and remaining depth work

The depth clients use upstream APIs and identify the following adapters, proof
obligations and possible contributions. Pins make each result reproducible; they
can be updated when upstream improvements help the challenge. Prefer a compatible,
reviewed dependency update to duplicating library code. Each update needs a coherent
toolchain/dependency set, compatibility review and certificate replays.

| Area | Concrete local evidence | Existing API and remaining work |
| --- | --- | --- |
| Writer-monad support transport | [Rounds.Support.writer_support](../CommitGolfDepth/Rounds/Support.lean) projects an output reachable under a writer handler back into the original program's support. | VCVio already has general simulation-support transport, and PolyFun has writer support projection at the challenge’s pins. The first candidate is a small named VCVio corollary for a witness in `WriterT.run`, generic over the oracle, monoid log and lawful base monad with exact support. No new support framework or writer instance is needed. |
| Nonadaptive batches preserving oracle correlations | [Batch.lean](../CommitGolfDepth/Rounds/Batch.lean) and [RoundMachine.lean](../CommitGolfDepth/Rounds/RoundMachine.lean) snapshot RAM inputs and count each captured request. Tests cover repeats, inverses and overwritten descriptors. | VCVio's `OracleSpec.batch`, `QueryImpl.batch` and `OracleSpec.unbatch` already exist at the challenge's pin. The remaining work is a RAM-to-batch refinement adapter. Upstream budgets charge a submitted empty round once; this machine charges zero rounds for an empty batch. Normalize that case while retaining the macro's work charge. Add a weighted unbatch lemma only if the adapter needs one that existing cost rules cannot supply. |
| Trace counts versus actual machine calls | The opt-in [span proof API](../CommitGolfDepth/Span/Proofs.lean) composes child and continuation trace bounds. | VCVio provides `OracleComp.IsMetered`, but the challenge's current pin predates it. Coordinate a compatible dependency update, then prove that the actual fork interpreter satisfies the upstream property. A trace bound for an arbitrary child runner does not establish its actual query count. |
| Work/span composition | [Trace.lean](../CommitGolfDepth/Span/Trace.lean) adds work and takes max only between child spans. [Archived scoring tests](https://github.com/Layr-Labs/commit.golf/blob/d45f94302f2c36881f34f4c4bb455321f64d4325/DepthPrototype/test_compare_scores.py) distinguish equal-work/equal-span computations with different finite-worker times. | A separate PolyFun design contribution could expose executed traces with distinct sequential and fork composition. An additive resource vector alone does not define span. An interpretation theorem must connect the trace to execution. |
| Memory views and independent children | [Memory.lean](../CommitGolfDepth/Span/Memory.lean), [Descriptors.lean](../CommitGolfDepth/Span/Descriptors.lean) and [Machine.lean](../CommitGolfDepth/Span/Machine.lean) prove frame preservation, sibling read-view independence and disjoint write reconciliation. | Factor reusable lemmas out of commit.golf's `Policy` before proposing them to riscv-zkvm or a shared memory library. Check riscv-zkvm's separation logic and existing handler-frame APIs for overlap first. The current proofs concern this guarded memory/oracle model, not arbitrary effect interchange. |
| API stability for solver proofs | The serial bootstraps copy the existing proof modules at exact pins; the verifier replays their full certificates. | Upstream compatibility aliases and deprecation periods reduce porting work. Every challenge repin still needs an explicit solver replay matrix. |

## Existing APIs and model differences

At the challenge's [VCVio pin](https://github.com/Verified-zkEVM/VCVio/tree/9054989327a7185ff19ef9ff0f119cccea479501),
[batch simulation](https://github.com/Verified-zkEVM/VCVio/blob/9054989327a7185ff19ef9ff0f119cccea479501/VCVio/OracleComp/SimSemantics/Batch.lean)
and [round/point budgets](https://github.com/Verified-zkEVM/VCVio/blob/9054989327a7185ff19ef9ff0f119cccea479501/VCVio/OracleComp/QueryTracking/QueryBound/Batch.lean)
already provide the generic batch interface. A new batch framework is not needed.
The adapter must preserve the shared sampled functions and keep descriptor/input
preparation in the machine's work accounting.

VCVio's current [metering API](https://github.com/Verified-zkEVM/VCVio/blob/d724b86e71b8f7bde03714759e1504be18809cf6/VCVio/OracleComp/QueryTracking/WriterCost/Meter.lean)
relates a writer's reported cost to independently counted oracle calls. It was added
in [VCVio #1054](https://github.com/Verified-zkEVM/VCVio/pull/1054), after the challenge's
current pin. Land the writer-support corollary in VCVio first, then choose one reviewed,
merged revision containing both additions. The metering merge `82e1c52` is the earliest
reference point containing `IsMetered`; the inspected main revision `d724b86` is a
broader candidate. Neither is automatically the final pin, which must also contain the
merged writer-support corollary.

Coordinate that update with [#248](https://github.com/Layr-Labs/commit.golf/pull/248).
It already selects Lean 4.36.0, as do both VCVio reference points; this dependency advance
needs no additional Lean-version change beyond #248. VCVio's lockfile changes PolyFun
from `528b3b1` at #248's current VCVio selection to `0e115dc` at the metering merge, or
`ecbda70` at the inspected main revision. Review the entire resolved dependency set,
including other transitive changes, and replay all solver certificates against it.

Because #248 is ready for review, change its dependency selection in a visible commit
and add a PR note identifying the revisions, dependency delta and validation results.
Rebase it onto master at merge time and validate that resulting head. A local equivalent
of `IsMetered` remains only a temporary fallback for a demonstrated migration blocker,
with its relation to the upstream property made explicit.

After that update, present the actual fork execution as a writer of its trace query
total and prove `IsMetered` for that presentation. An arbitrary child runner can make
a query and return a zero-query trace, so compatibility must be proved for the real runner.
The full certificate's honest query-budget field remains a separate obligation.
Typed extractor paths provide design precedent but prove neither binding/hiding
nor CPU depth for these clients.

[PolyFun at the challenge's pin](https://github.com/Verified-zkEVM/PolyFun/blob/4181c82238142d9b73403fbf4c4b13e1a801e400/PolyFun/PFunctor/Free/Parallel.lean)
provides parallel syntax and fixes left-before-right handler order. Its counterexample
excludes unrestricted handler interchange. The pinned
[quantitative API](https://github.com/Verified-zkEVM/PolyFun/blob/4181c82238142d9b73403fbf4c4b13e1a801e400/PolyFun/Realizability/Quantitative.lean)
tracks work, queries, traffic and peak represented sizes. These facts do not replace
an execution-to-cost proof. The rounds in current PolyFun polynomial-run contracts
count visible steps; they are not automatically this challenge's oracle rounds or
fork span.

## Suggested order

1. Land a small VCVio writer-support corollary with a test using this client's run projection.
2. Select one merged dependency revision containing both the corollary and `IsMetered`, update the full dependency set through #248, and replay the certificates. Then prove the actual fork interpreter's metering property.
3. The RAM-to-batch refinement adapter, including the empty-round case.
4. A separate PolyFun work/span design proposal with an executed consumer.

Large-artifact encoding and kernel performance are candidates for separate Lean/Mathlib
or shared-tooling review. The generated-artifact alias is the current mitigation;
its success does not establish practical equality for arbitrary encodings. A physical
fork-machine backend is also separate from the abstract span specification.

Expected-time extraction, security-parameter families and extractor self-computation
budgets are not required by these binding/hiding tracks. Revisit them only when an
extractability or asymptotic track has a concrete specification and client.
