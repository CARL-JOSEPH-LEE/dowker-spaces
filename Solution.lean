module

public import Mathlib
public import Paper

@[expose] public section

namespace Registry

open Set

/-- Every open cover admits a locally countable open refinement. -/
def ParaLindelof (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) → ⋃₀ U = Set.univ →
    ∃ V : Set (Set X), (∀ v ∈ V, IsOpen v ∧ ∃ u ∈ U, v ⊆ u) ∧ ⋃₀ V = Set.univ ∧
      ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ {v ∈ V | (v ∩ W).Nonempty}.Countable

/-- Every countable open cover admits a locally finite open refinement. -/
def CountablyParacompact (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set (Set X), U.Countable → (∀ u ∈ U, IsOpen u) → ⋃₀ U = univ →
    ∃ V : Set (Set X), (∀ v ∈ V, IsOpen v ∧ ∃ u ∈ U, v ⊆ u) ∧ ⋃₀ V = univ ∧
      ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ {v ∈ V | (v ∩ W).Nonempty}.Finite

/-- One space combines the real injection and the para-Lindelöf property with failure of countable paracompactness. -/
theorem joint :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T4Space X ∧ Cardinal.mk X = Cardinal.continuum ∧
      ParaLindelof X ∧ ¬ CountablyParacompact X ∧
      ∃ f : X → ℝ, Continuous f ∧ Function.Injective f := Dowker.Paper.joint

end Registry
