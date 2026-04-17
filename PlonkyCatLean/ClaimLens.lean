import PlonkyCatLean.Basic
/-!
# PlonkyCatLean.ClaimLens

The `ClaimLens` structure: split a composite claim into a part and residue,
rejoin them, with two round-trip laws guaranteeing consistency.

These laws are the formal counterparts of the Rust `check_join_split` and
`check_split_join` default trait methods.
-/

namespace PlonkyCatLean

/-- A lens for projecting a composite claim into a sub-functor's claim
and residue, then rejoining.  The two laws ensure the split/join are
inverses on the reachable set. -/
structure ClaimLens (Whole Part Residue Error : Type) where
  split : Whole -> Except Error (Part × Residue)
  join  : Part -> Residue -> Except Error Whole
  /-- Law 1: `join (split w) = w` for any whole that splits successfully. -/
  join_split : forall (w : Whole) (p : Part) (r : Residue),
    split w = .ok (p, r) -> join p r = .ok w
  /-- Law 2: `split (join p r) = (p, r)` for any part/residue that joins successfully. -/
  split_join : forall (p : Part) (r : Residue) (w : Whole),
    join p r = .ok w -> split w = .ok (p, r)

end PlonkyCatLean
