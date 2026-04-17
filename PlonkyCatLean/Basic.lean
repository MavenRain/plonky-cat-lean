import KanTactics
/-!
# PlonkyCatLean.Basic

Core type definitions translating the Rust `ReductionFunctor` trait
from `plonky-cat-reduce`.  No proofs; pure definitions.
-/

namespace PlonkyCatLean

/-- Prover's step result: either continue with a new claim, witness, and
round message, or terminate with a final claim, witness, and base opening. -/
inductive ProverStep (C W M O : Type) : Type where
  | continue_ : C -> W -> M -> ProverStep C W M O
  | done      : C -> W -> O -> ProverStep C W M O

/-- Verifier's step result: either continue with a new claim, or
terminate with a final claim and base opening. -/
inductive VerifierStep (C O : Type) : Type where
  | continue_ : C -> VerifierStep C O
  | done      : C -> O -> VerifierStep C O

/-- A reduction functor: the categorical abstraction unifying FRI, sumcheck,
and their compositions.  Translates the Rust `ReductionFunctor` trait.

All state lives in `Claim` and `Witness`; the functor is a type-level
object with no runtime self parameter.  `proverStep` and `verifierStep`
are pure functions returning `Except` (the Lean equivalent of Rust's
`Result`). -/
structure ReductionFunctor where
  Claim       : Type
  Witness     : Type
  RoundMsg    : Type
  Challenge   : Type
  BaseOpening : Type
  Error       : Type
  proverStep  : Claim -> Witness -> Challenge ->
                 Except Error (ProverStep Claim Witness RoundMsg BaseOpening)
  verifierStep : Claim -> RoundMsg -> Challenge ->
                 Except Error (VerifierStep Claim BaseOpening)

end PlonkyCatLean
