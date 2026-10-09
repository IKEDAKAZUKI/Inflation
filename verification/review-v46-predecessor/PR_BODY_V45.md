# Review v45. Original integral residual certificates and verified hosted recovery

Published `cdc292ece18b3dd6aaba649eac96237e5d1651a3` from parent `b49296c9161088518c9af00c8c6d3face1cb29be` on `formalize/unified-manuscript`.
**The complete exact-source local verification and the matching-head disk-safe Lean CI #1, attempt 1, passed. Full paper completion remains false.** Main and private visibility are preserved.

[Matching-head CI](https://github.com/IKEDAKAZUKI/Inflation/actions/runs/37701639128) · [Immutable local receipt](https://github.com/IKEDAKAZUKI/Inflation/blob/cdc292ece18b3dd6aaba649eac96237e5d1651a3/verification/review-v45-final-local-r1/RESULT.json) · [Review response](https://github.com/IKEDAKAZUKI/Inflation/blob/cdc292ece18b3dd6aaba649eac96237e5d1651a3/paper/REVIEW_V45_RESPONSE.md) · [Exact accepted scope](https://github.com/IKEDAKAZUKI/Inflation/blob/cdc292ece18b3dd6aaba649eac96237e5d1651a3/paper/REVIEW_V45_ACCEPTANCE.json) · [Ten independent original-source propositions](https://github.com/IKEDAKAZUKI/Inflation/blob/cdc292ece18b3dd6aaba649eac96237e5d1651a3/Mukanov/Paper/ReviewV45Spec.lean)

## Original physical scope preserved

All prior finite-turn definitions, the reference vacuum at xi=250, its uninterrupted evolution, and the actual entropy marginal retained at xLambda=20 remain byte-identical. The original replacement channel, Sp4 implementers, actual signed partial-transpose Williamson decomposition, logarithmic negativity, one/two-mode squared-trace purity, all-rank and positive-hS results, QSI results and Theorem 2 covariance scope are preserved.

## Newly proved integral residual bound

For the original F'=KF and an approximation A'=KA+R, the same relative error E=A^(-1)F obeys E'=-A^(-1)RE. A proved continuous envelope q(t) >= ||A(t)^(-1)R(t)|| and initial error delta give

    ||A(x)^(-1)F(x)-I|| <= (1+delta) exp(integral_a^x q)-1
    ||F(x)-A(x)|| <= ||A(x)|| [(1+delta) exp(integral_a^x q)-1].

The generic norm comparison is proved by a right-slope comparison and a vanishing positive perturbation. It does not require differentiability of the norm. The determinant/invertibility assumptions belong to the approximation A and stay explicit. Residual and inverse bounds are mathematical certificate inputs, not outcomes inferred from numerical agreement or a symplecticity check.

`original_integral_residual_covariance_bound` transfers the same propagator and input-covariance error to the original state covariance. Exact scalar cell-budget composition is proved for any finite list. The integrated bound is compared with a valid constant residual envelope for the same approximation. This gives no universal superiority claim over unrelated raw-generator estimates.

`finite_turn_integral_residual_enclosure` uses the original constructed `finiteTurnNFundamental` and its proved original e-fold equation. Its original initial value at xi=250 is derived. `finite_turn_integral_covariance_enclosure` bounds the same uninterrupted reference covariance by epsilon(t) [||A(t)||+epsilon(t)/2], where epsilon(t)=||A(t)|| [(1+delta) exp(integral_Ni^t q)-1].

The benchmark preparation inequality Ni<=6 is itself proved. `original_finite_turn_endpoint_integral_enclosure` retains the exact original Nf=6 endpoint and physical parameters. No new initial-time ordering premise is supplied by the caller. The continuous certificate-envelope assumption does not alter the underlying locally-L1 physical IVP or Theorem 2.

## Complete verification

All four new modules were freshly rebuilt from absent generated objects in one complete pinned `lake build`. All 11 local verification stages passed. All 57 mandatory guard suites passed with 2,463 executions, including repetitions in historical aggregate suites. All 53 prior suites remain.

The 17-generation audit passed all 4,562 named targets, comprising all 4,526 prior targets and 36 new declarations. Ten independent complete-type propositions retain the same original matrix equation, approximation residual, initialization, covariance and final time. Source and statement guards reject premise changes and substitute objects. These counts describe verification scope.

All 885 final source fingerprints remained unchanged and match the committed Git blobs. All 4,436 protected parent files are byte-preserved. Lean and mathlib pins, tracked dependency sources and original workflows are preserved. Failed development and predecessor-hosted receipts remain separate from accepted proof and release evidence. Axiom-dependency inspection is distinct from replay in an alternative kernel implementation.

The downloaded hosted audit artifact matches GitHub's digest and passes the full exact-current-source validator. The hosted and local audit logs are identical: `True`.

Local receipt SHA-256 `e03f34caf29ea5ce67824f08374d672aa71b814ca316c2ae408c8e7964f8b21d`.
Source-inventory SHA-256 `9b510c817c14b5ef0eab121aab742bf684419645827dae4fad51477d96327f90`.
Hosted audit archive SHA-256 `5777d91a0e5e7b40598a7a630b75686d26730cfc3375de1cced5543300dce5d2`.
Hosted audit log SHA-256 `6b11b54b080c447edaf6f67a064e997e1957f863cebfa77189bceea260dd3949`.
Hosted disk-report archive SHA-256 `0cdadcfab6cd9e1fb44bd4cae81edf4a4cdf6c40379b5f00ed0e2e83a82dcfbb`.

## Disk-capacity failure resolved without weakening checks

The predecessor's [CI #53](https://github.com/IKEDAKAZUKI/Inflation/actions/runs/37683868304) remains a recorded failed run. It reported `resource exhausted (error code: 28, no space left on device)` while building the finite-turn certificate module. Its logs and metadata are preserved in [the predecessor evidence](https://github.com/IKEDAKAZUKI/Inflation/blob/cdc292ece18b3dd6aaba649eac96237e5d1651a3/verification/review-v45-predecessor/CI53_METADATA.json). The v44 local proof verification had succeeded.

The original `lean.yml` remains byte-identical. The additive `lean-disk-safe.yml` is mechanically checked against it and retains every original verification step. The extra preparation executes only on a disposable same-repository GitHub-hosted Linux runner. It excludes developer hosts, self-hosted runners, the repository, Lean, mathlib and all proof artifacts. Only fixed unused preinstalled tools are removed.

Verified available disk increased from 13.25 GiB to 34.80 GiB before dependencies and the full build. The 28 GiB floor passed. The complete hosted job then passed.

One non-force source push and one explicit activation-label event produced one matching-head full Lean run and one executed runner job, with 883 seconds wall time. This is measured runtime, not an invoice estimate. No ready-for-review event, workflow dispatch, rerun, merge, original-workflow change, pin change or visibility change was requested. The one-shot activation label is removed after recording this result.

## Remaining original obligations

Full paper completion remains false. C1-C3 require the regular metaplectic local section and Schwartz/common-operator domain, the original symmetric quadratic generator and a global strong or locally-AC lift. G1 requires the complete covariant geometry, quadratic action, smooth completion and jets. H1 requires the integer Hankel order-zero/order-one continuation. N2-N3 require actual numerical residual/inverse enclosures, original root brackets with uniqueness and exclusion, full-interval purity signs and original rounded values/figures. A general merely-L1 residual envelope remains an extension beyond the continuous-envelope theorem added here.

No numerical root, late negativity, or purity-monotonicity certificate is claimed. [Next original obligations](https://github.com/IKEDAKAZUKI/Inflation/blob/cdc292ece18b3dd6aaba649eac96237e5d1651a3/paper/NEXT_AFTER_V45.md). [Preserved previous PR narrative](https://github.com/IKEDAKAZUKI/Inflation/blob/cdc292ece18b3dd6aaba649eac96237e5d1651a3/verification/review-v45-predecessor/PR_BODY_BEFORE_V45.md). [Preserved v44 mathematical response](https://github.com/IKEDAKAZUKI/Inflation/blob/cdc292ece18b3dd6aaba649eac96237e5d1651a3/paper/REVIEW_V44_RESPONSE.md).

<details>
<summary>Complete post-commit hosted verification receipt</summary>

```json
{
  "schema_version": 1,
  "observed_at_utc": "2026-10-07T23:34:51.563573+00:00",
  "repository": "IKEDAKAZUKI/Inflation",
  "commit": "cdc292ece18b3dd6aaba649eac96237e5d1651a3",
  "workflow": "Lean verification (disk-safe)",
  "run_id": 37701639128,
  "run_number": 1,
  "run_attempt": 1,
  "run_url": "https://github.com/IKEDAKAZUKI/Inflation/actions/runs/37701639128",
  "event": "pull_request",
  "conclusion": "success",
  "audit_counts": [
    1971,
    106,
    103,
    102,
    103,
    55,
    41,
    199,
    90,
    103,
    233,
    412,
    102,
    276,
    351,
    279,
    36
  ],
  "total_audit_targets": 4562,
  "passed": true,
  "artifact_audit_verified": true,
  "archive_digest_matches_github": true,
  "workflow_dispatches_by_observer": 0,
  "workflow_reruns_by_observer": 0,
  "full_paper_complete": false,
  "alternative_kernel_replay_claimed": false,
  "job_count": 1,
  "job_id": 113066220490,
  "job_started_at": "2026-10-07T23:19:52Z",
  "job_completed_at": "2026-10-07T23:34:35Z",
  "job_wall_seconds": 883.0,
  "wall_time_is_invoice_cost": false,
  "artifact_id": 11518451732,
  "artifact_name": "lean-axiom-audit-cdc292ece18b3dd6aaba649eac96237e5d1651a3",
  "github_artifact_digest": "sha256:5777d91a0e5e7b40598a7a630b75686d26730cfc3375de1cced5543300dce5d2",
  "archive_sha256": "5777d91a0e5e7b40598a7a630b75686d26730cfc3375de1cced5543300dce5d2",
  "audit_log_sha256": "6b11b54b080c447edaf6f67a064e997e1957f863cebfa77189bceea260dd3949",
  "artifact_audit_validator_exit_code": 0,
  "artifact_audit_validator_output": "axiom dependency audit OK: 4562/4562 targets; legacy=1971; v30=106; v31=103; v32=102; v33=103; v34=55; v35=41; v36=199; v37=90; v38=103; v39=233; v40=412; v41=102; v42=276; v43=351; v44=279; v45=36; allowlist=['Classical.choice', 'Quot.sound', 'propext']",
  "artifact_audit_validation_log_sha256": "e12e065d944422b4b80ecc007dc940c788a38b08755339e6f329404ad3d6481c",
  "disk_artifact_sha256": "0cdadcfab6cd9e1fb44bd4cae81edf4a4cdf6c40379b5f00ed0e2e83a82dcfbb",
  "disk_artifact_verified": true,
  "free_bytes_before_preparation": 14230994944,
  "free_bytes_after_preparation": 37367971840,
  "disposable_tools_removed": [
    "/usr/local/lib/android",
    "/usr/share/dotnet",
    "/opt/hostedtoolcache/CodeQL",
    "/usr/share/swift"
  ],
  "local_receipt_sha256": "e03f34caf29ea5ce67824f08374d672aa71b814ca316c2ae408c8e7964f8b21d",
  "source_inventory_sha256": "9b510c817c14b5ef0eab121aab742bf684419645827dae4fad51477d96327f90",
  "source_inputs": 885,
  "local_source_inputs_still_match": true,
  "guard_summary": {
    "passed": true,
    "suites": 57,
    "executions": 2463
  },
  "hosted_audit_log_identical_to_local": true,
  "pr_head_sha": "cdc292ece18b3dd6aaba649eac96237e5d1651a3",
  "main_sha": "22305f93aa21973d5f660e43ffc3cc7611e101f2",
  "repository_private": true,
  "same_head_complete_lean_run_count": 1,
  "same_head_runs": [
    {
      "id": 37701639128,
      "name": "Lean verification (disk-safe)",
      "run_number": 1,
      "run_attempt": 1,
      "event": "pull_request",
      "status": "completed",
      "conclusion": "success",
      "head_sha": "cdc292ece18b3dd6aaba649eac96237e5d1651a3"
    },
    {
      "id": 37701628571,
      "name": "One-shot PR3 v33 local proof cache",
      "run_number": 13,
      "run_attempt": 1,
      "event": "pull_request",
      "status": "completed",
      "conclusion": "skipped",
      "head_sha": "cdc292ece18b3dd6aaba649eac96237e5d1651a3"
    }
  ],
  "verified_at_utc": "2026-10-07T23:35:00.599319+00:00"
}
```

</details>
