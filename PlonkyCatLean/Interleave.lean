import PlonkyCatLean.Basic
import PlonkyCatLean.ClaimLens
/-!
# PlonkyCatLean.Interleave

The `ClaimAdapter` structure and the `interleave` combinator.
All definitions are `@[reducible]` so that equational proofs
reduce by definitional computation.
-/

namespace PlonkyCatLean

structure InterleavedMsg (MA MB : Type) where
  msgA : MA
  msgB : MB

inductive InterleaveError (EA EB EAd : Type) where
  | inA       : EA -> InterleaveError EA EB EAd
  | inB       : EB -> InterleaveError EA EB EAd
  | adapter   : EAd -> InterleaveError EA EB EAd
  | doneDesync : InterleaveError EA EB EAd

structure ClaimAdapter where
  A : ReductionFunctor
  B : ReductionFunctor
  Shared : Type
  SharedWitness : Type
  SharedOpening : Type
  AdError : Type
  lensA  : ClaimLens Shared A.Claim (B.Claim) AdError
  lensB  : ClaimLens Shared B.Claim (A.Claim) AdError
  wlensA : ClaimLens SharedWitness A.Witness (B.Witness) AdError
  wlensB : ClaimLens SharedWitness B.Witness (A.Witness) AdError
  combineOpenings : A.BaseOpening -> B.BaseOpening -> Except AdError SharedOpening
  sameChallenge : A.Challenge = B.Challenge

@[reducible]
def interleaveVerifierB
    (ad : ClaimAdapter) (resA : ad.B.Claim)
    (aResult : VerifierStep ad.A.Claim ad.A.BaseOpening)
    (msgB : ad.B.RoundMsg) (chB : ad.B.Challenge)
    : Except (InterleaveError ad.A.Error ad.B.Error ad.AdError)
             (VerifierStep ad.Shared ad.SharedOpening) :=
  match aResult with
  | .continue_ ca2 =>
    match ad.lensA.join ca2 resA with
    | .error e => .error (.adapter e)
    | .ok mid =>
      match ad.lensB.split mid with
      | .error e => .error (.adapter e)
      | .ok (cb, resB) =>
        match ad.B.verifierStep cb msgB chB with
        | .error e => .error (.inB e)
        | .ok (.continue_ cb2) =>
          match ad.lensB.join cb2 resB with
          | .ok final_c => .ok (.continue_ final_c)
          | .error e => .error (.adapter e)
        | .ok (.done _ _) => .error (.doneDesync)
  | .done ca_f oa =>
    match ad.lensA.join ca_f resA with
    | .error e => .error (.adapter e)
    | .ok mid =>
      match ad.lensB.split mid with
      | .error e => .error (.adapter e)
      | .ok (cb, resB) =>
        match ad.B.verifierStep cb msgB chB with
        | .error e => .error (.inB e)
        | .ok (.done cb_f ob) =>
          match ad.lensB.join cb_f resB with
          | .ok final_c =>
            match ad.combineOpenings oa ob with
            | .ok opening => .ok (.done final_c opening)
            | .error e => .error (.adapter e)
          | .error e => .error (.adapter e)
        | .ok (.continue_ _) => .error (.doneDesync)

@[reducible]
def interleaveVerifierStep
    (ad : ClaimAdapter)
    (claim : ad.Shared) (msg : InterleavedMsg ad.A.RoundMsg ad.B.RoundMsg)
    (r : ad.A.Challenge)
    : Except (InterleaveError ad.A.Error ad.B.Error ad.AdError)
             (VerifierStep ad.Shared ad.SharedOpening) :=
  match ad.lensA.split claim with
  | .error e => .error (.adapter e)
  | .ok (ca, resA) =>
    let chB : ad.B.Challenge := ad.sameChallenge ▸ r
    match ad.A.verifierStep ca msg.msgA r with
    | .error e => .error (.inA e)
    | .ok aResult => interleaveVerifierB ad resA aResult msg.msgB chB

@[reducible]
def interleave (ad : ClaimAdapter) : ReductionFunctor where
  Claim       := ad.Shared
  Witness     := ad.SharedWitness
  RoundMsg    := InterleavedMsg ad.A.RoundMsg ad.B.RoundMsg
  Challenge   := ad.A.Challenge
  BaseOpening := ad.SharedOpening
  Error       := InterleaveError ad.A.Error ad.B.Error ad.AdError
  proverStep  := fun _claim _witness _challenge => .error .doneDesync
  verifierStep := interleaveVerifierStep ad

end PlonkyCatLean
