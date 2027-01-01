module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Conjectures.BookProblems.RealParaDowker
public import Expansion
public import Supplement

@[expose] public section

/-! A single witness for all three questions, with the product test
available for every T₁ factor containing a nonclosed countable set. -/

namespace Dowker

open WatsonCover

theorem one_space :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T4Space X ∧ Cardinal.mk X = Cardinal.continuum ∧
      (∃ f : X → ℝ, Continuous f ∧ Function.Injective f) ∧
      ParaLindelof X ∧ ¬ CountablyParacompact X ∧
      ¬ NormalSpace (X × unitInterval) ∧
      ∀ (Y : Type) (_ : TopologicalSpace Y), T1Space Y →
        (∃ S : Set Y, S.Countable ∧ ¬ IsClosed S) → ¬ NormalSpace (X × Y) := by
  obtain ⟨X, t, ⟨h, bad⟩, pl, inj, size⟩ := Conjectures.BookProblems.RealParaDowker
  have fail : ¬ CountablyParacompact X := fun cp => bad (normal_product cp unitInterval)
  exact ⟨X, t, h, size, inj, pl, fail, bad, (iff_obstruction X).mp fail⟩

end Dowker
