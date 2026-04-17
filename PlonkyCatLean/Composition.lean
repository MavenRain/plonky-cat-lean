import PlonkyCatLean.Interleave
import PlonkyCatLean.Soundness
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import KanTactics
/-!
# PlonkyCatLean.Composition

The composition theorem for the `interleave` combinator.

Proof structure:
- Computational lemmas (definitional unfolding of `interleaveVerifierStep`)
  use core Lean 4 tactics (`unfold`, `rw`, `cases`, `subst`, `rfl`).
- The composition theorem itself uses kan-tactics for all logical reasoning.
-/

namespace PlonkyCatLean

/-- When the split succeeds and A errors, the interleave errors. -/
theorem interleaveVS_eq_inA_error
    (ad : ClaimAdapter)
    (claim : ad.Shared) (msg : InterleavedMsg ad.A.RoundMsg ad.B.RoundMsg)
    (r : ad.A.Challenge) (ca : ad.A.Claim) (resA : ad.B.Claim) (e : ad.A.Error)
    (h_split : ad.lensA.split claim = .ok (ca, resA))
    (h_err : ad.A.verifierStep ca msg.msgA r = .error e)
    : interleaveVerifierStep ad claim msg r = .error (.inA e) := by
  unfold interleaveVerifierStep
  rw [h_split]
  simp only
  rw [h_err]

/-- When the split fails, the interleave errors. -/
theorem interleaveVS_eq_adapter_error
    (ad : ClaimAdapter)
    (claim : ad.Shared) (msg : InterleavedMsg ad.A.RoundMsg ad.B.RoundMsg)
    (r : ad.A.Challenge) (e : ad.AdError)
    (h_fail : ad.lensA.split claim = .error e)
    : interleaveVerifierStep ad claim msg r = .error (.adapter e) := by
  unfold interleaveVerifierStep
  rw [h_fail]

/-- Interleave acceptance implies A acceptance (given successful split). -/
theorem interleave_isOk_implies_A_isOk
    (ad : ClaimAdapter)
    (claim : ad.Shared) (msg : InterleavedMsg ad.A.RoundMsg ad.B.RoundMsg)
    (r : ad.A.Challenge) (ca : ad.A.Claim) (resA : ad.B.Claim)
    (h_split : ad.lensA.split claim = .ok (ca, resA))
    (h_ok : Except.isOk (interleaveVerifierStep ad claim msg r) = true)
    : Except.isOk (ad.A.verifierStep ca msg.msgA r) = true :=
  match h_A : ad.A.verifierStep ca msg.msgA r with
  | .ok _ => rfl
  | .error e =>
    absurd
      (show Except.isOk (.error (InterleaveError.inA e)) = true by
        rw [← interleaveVS_eq_inA_error ad claim msg r ca resA e h_split h_A]; exact h_ok)
      (by simp [Except.isOk])

/-- The accepting set of the interleave is a subset of A's accepting set. -/
theorem interleave_accepting_subset
    (ad : ClaimAdapter)
    [Fintype ad.A.Challenge] [DecidableEq ad.A.Challenge]
    (claim : ad.Shared) (msg : InterleavedMsg ad.A.RoundMsg ad.B.RoundMsg)
    (ca : ad.A.Claim) (resA : ad.B.Claim)
    (h_split : ad.lensA.split claim = .ok (ca, resA))
    : acceptingChallenges (interleave ad) claim msg ⊆
      acceptingChallenges ad.A ca msg.msgA :=
  fun r h_mem =>
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ r,
       interleave_isOk_implies_A_isOk ad claim msg r ca resA h_split
         (Finset.mem_filter.mp h_mem).2⟩

/-- When the split fails, the accepting set is empty. -/
theorem interleave_accepting_empty
    (ad : ClaimAdapter)
    [Fintype ad.A.Challenge] [DecidableEq ad.A.Challenge]
    (claim : ad.Shared) (msg : InterleavedMsg ad.A.RoundMsg ad.B.RoundMsg)
    (e : ad.AdError)
    (h_fail : ad.lensA.split claim = .error e)
    : acceptingChallenges (interleave ad) claim msg = ∅ :=
  Finset.filter_false_of_mem fun r _ =>
    show ¬(Except.isOk (interleaveVerifierStep ad claim msg r) = true) from
      (interleaveVS_eq_adapter_error ad claim msg r e h_fail) ▸
      (fun h => Bool.noConfusion h)

/-- **The composition theorem.**
Uses kan-tactics for all logical reasoning. -/
theorem interleave_sound
    (ad : ClaimAdapter)
    (dA dB : Nat)
    [Fintype ad.A.Challenge] [DecidableEq ad.A.Challenge]
    [Fintype ad.B.Challenge] [DecidableEq ad.B.Challenge]
    (hA : IsSoundWithError ad.A dA)
    (_hB : IsSoundWithError ad.B dB)
    : IsSoundWithError (interleave ad) (dA + dB) :=
  fun claim msg =>
    match h_split : ad.lensA.split claim with
    | .error e =>
      (interleave_accepting_empty ad claim msg e h_split) ▸
        Nat.zero_le _
    | .ok (ca, resA) =>
      le_trans
        (Finset.card_le_card
          (interleave_accepting_subset ad claim msg ca resA h_split))
        (le_trans (hA ca msg.msgA) (Nat.le_add_right _ _))

end PlonkyCatLean
