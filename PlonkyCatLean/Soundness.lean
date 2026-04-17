import PlonkyCatLean.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
/-!
# PlonkyCatLean.Soundness

Defines soundness for a `ReductionFunctor` via a cardinality bound on
the set of challenges the verifier accepts under a false claim.
-/

namespace PlonkyCatLean

/-- Whether an `Except` value is `ok`. -/
def Except.isOk {E A : Type} : Except E A -> Bool
  | .ok _    => true
  | .error _ => false

/-- The set of challenges where the verifier does not reject a given claim
and round message. -/
noncomputable def acceptingChallenges
    (R : ReductionFunctor)
    (claim : R.Claim)
    (msg : R.RoundMsg)
    [Fintype R.Challenge]
    [DecidableEq R.Challenge]
    : Finset R.Challenge :=
  Finset.univ.filter fun r =>
    Except.isOk (R.verifierStep claim msg r)

/-- A `ReductionFunctor` is sound with error bound `d` if, for every
claim and message, the number of accepting challenges is at most `d`. -/
def IsSoundWithError
    (R : ReductionFunctor)
    (d : Nat)
    [Fintype R.Challenge]
    [DecidableEq R.Challenge]
    : Prop :=
  forall (claim : R.Claim) (msg : R.RoundMsg),
    (acceptingChallenges R claim msg).card ≤ d

end PlonkyCatLean
