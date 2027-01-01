module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Conjectures.BookProblems.Watson39

@[expose] public section

/-!
A standard consequence of the covering property, included to clarify
the distinction between local countability and disjointness.
A discrete indexed family admits an open expansion which is locally
countable in the indices. No closedness or separation axiom is needed.
-/

namespace Dowker
open Set

variable {X : Type*} [TopologicalSpace X] {I : Type*}

theorem locallyCountableExpansion (pl : WatsonCover.ParaLindelof X)
    (F : I → Set X)
    (hd : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      {i | (F i ∩ U).Nonempty}.Subsingleton) :
    ∃ G : I → Set X, (∀ i, IsOpen (G i) ∧ F i ⊆ G i) ∧
      ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
        {i | (G i ∩ W).Nonempty}.Countable := by
  classical
  let A : Set (Set X) := {U | IsOpen U ∧ {i | (F i ∩ U).Nonempty}.Subsingleton}
  have cov : ⋃₀ A = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨U, o, hx, s⟩ := hd x
    exact mem_sUnion.mpr ⟨U, ⟨o, s⟩, hx⟩
  obtain ⟨V, hV, cv, loc⟩ := pl A (fun _ h => h.1) cov
  let G := fun i => ⋃₀ {U ∈ V | (F i ∩ U).Nonempty}
  refine ⟨G, ?_, ?_⟩
  · intro i
    refine ⟨isOpen_sUnion (fun U h => (hV U h.1).1), ?_⟩
    intro x hx
    obtain ⟨U, hu, hxu⟩ := mem_sUnion.mp (show x ∈ ⋃₀ V by rw [cv]; trivial)
    exact mem_sUnion.mpr ⟨U, ⟨hu, x, hx, hxu⟩, hxu⟩
  · intro x
    obtain ⟨W, ow, xw, count⟩ := loc x
    refine ⟨W, ow, xw, ?_⟩
    have small : ∀ U ∈ V, {i | (F i ∩ U).Nonempty}.Countable := by
      intro U h
      obtain ⟨B, hb, sub⟩ := (hV U h).2
      apply hb.2.countable.mono
      rintro i ⟨z, hi, hz⟩
      exact ⟨z, hi, sub hz⟩
    refine (count.biUnion (fun U hu => small U hu.1)).mono ?_
    rintro i ⟨y, hyg, hyw⟩
    obtain ⟨U, ⟨hu, touch⟩, hy⟩ := mem_sUnion.mp hyg
    exact mem_biUnion ⟨hu, y, hy, hyw⟩ touch

end Dowker
