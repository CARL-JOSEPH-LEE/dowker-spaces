module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Transfer
public import Supplement
public import Conjectures.BookProblems.Watson39

@[expose] public section

/-!
# A Submetrizable Para-Lindelöf Dowker Space

The direct covering proof of Theorem 1.1. This file uses the original
topology and separation arguments, and proves failure of countable
paracompactness by the cover of initial levels, without a product criterion.
See docs/paper.md for the numbered statements.
-/

noncomputable section
open Set BothLayers BothLayers.Geometry WatsonCover
open ParaLayers (Tag)
open BernsteinLayers (μ)
open scoped Classical

namespace Dowker.Paper

/-- The common support, its mass bound and a level-zero witness are
obtained together for each sequence of upper-tail neighborhoods. -/
theorem commonPoint (w : Work)
    (ht : ∀ N x, N ≤ x.2 → slice w.a x ⊆ w.G N x) :
    ∃ b : ℝ, ∃ C : Reservoir, 1 ≤ μ C.C ∧ ∃ s ∈ w.a.A b 0,
      s ∈ C.C ∧ ∀ N, s ∈ w.G N (b,0) := by
  let M := hull w {Sum.inl ⟨∅⟩}
  have hM : M.Countable := countHull w (countable_singleton _)
  have seed : Tag.mk ∅ ∈ tags M := subHull w _ (mem_singleton _)
  obtain ⟨D,hμ,_⟩ := scenario w hM (closedHull w _) seed
  exact ⟨D.b,D.C,hμ,meetAtZero w D ht⟩

/-- The same covering, local constancy and separation data as in the
archived proof, now with the level-zero argument as the tail witness. -/
def geometryOf (d : Data) : Geometry where
  a := d.a
  u := d.u
  R := d.R
  countable := d.countable
  constant := d.constant
  covering := d.covering
  tails := by
    intro G sendsG tailsG
    obtain ⟨b,_,_,s,ha,_,hs⟩ := commonPoint ⟨d,G,sendsG⟩ tailsG
    exact ⟨(b,0),s,ha,hs⟩

/-- The actual space in the construction can be taken with all its
labels irrational and in the interval of length three. -/
theorem labeledSpace : ∃ d : Geometry, ∀ p : Point d, p.t ∈ Icc (0 : ℝ) 3 \ rationals := by
  obtain ⟨a,ha⟩ := boundedFibers
  obtain ⟨u,hu⟩ := coding
  obtain ⟨R,hR⟩ := ownersExist a u
  exact ⟨geometryOf ⟨a,u,R,hu,hR⟩,fun p => ha p.col p.level p.belongs⟩

/-- In the topology, the upper tails are closed and have empty intersection. -/
theorem closedTails (d : Geometry) :
    (∀ n : ℕ, IsClosed {p : Point d | n ≤ p.level}) ∧
      (⋂ n : ℕ, {p : Point d | n ≤ p.level}) = ∅ := by
  constructor
  · intro n
    rw [← isOpen_compl_iff]
    simpa only [compl_ofPred,not_le] using (initialOpen (d := d) n)
  · exact eq_empty_of_forall_notMem fun p hp =>
      Nat.not_succ_le_self p.level (mem_iInter.mp hp (p.level+1))

/-- Equation (1), stated for open subsets of the topological space. -/
theorem meetOpenTails (d : Data) (G : ℕ → Set (Point (geometryOf d)))
    (ho : ∀ n, IsOpen (G n)) (ht : ∀ n, {p | n ≤ p.level} ⊆ G n) :
    ∃ p, p.level = 0 ∧ p ∈ ⋂ n, G n := by
  let w : Work := ⟨d,fun n => window (G n),fun n => window_sends (ho n)⟩
  obtain ⟨b,_,_,s,ha,_,hs⟩ := commonPoint w (fun n x hn z hz =>
    (mem_window (ho n) ⟨x.1,x.2,z,hz⟩).mpr (ht n hn))
  let p : Point (geometryOf d) := ⟨b,0,s,ha⟩
  exact ⟨p,rfl,mem_iInter.mpr fun n => (mem_window (ho n) p).mp (hs n)⟩

/-- The initial levels form a countable open cover. Any locally finite
refinement would be point-finite, contradicting the common-point property. -/
theorem notCountablyParacompact (d : Geometry) : ¬ CountablyParacompact (Point d) := by
  let U (n : ℕ) := {p : Point d | p.level < n}
  have opened : ∀ V ∈ range U, IsOpen V := by
    rintro _ ⟨n,rfl⟩
    exact initialOpen n
  have covers : ⋃₀ range U = univ := by
    apply eq_univ_of_forall
    intro p
    exact mem_sUnion.mpr ⟨U (p.level+1),mem_range_self _,Nat.lt_succ_self _⟩
  intro cp
  obtain ⟨V,op,cv,loc⟩ := cp (range U) (countable_range U) opened covers
  apply BothLayers.noPointFinite d V (fun v hv => (op v hv).1)
  · exact fun p => mem_sUnion.mp (cv.symm ▸ (mem_univ p))
  · intro v hv
    obtain ⟨_,⟨n,rfl⟩,hs⟩ := (op v hv).2
    exact ⟨n,fun _ h => hs h⟩
  · intro p
    obtain ⟨W,_,hp,hfin⟩ := loc p
    exact hfin.subset fun v hv => ⟨hv.1,p,hv.2,hp⟩

/-- Theorem 1.1. One witness for Problems 492, 502 (= Watson 40) and
Watson 39. T4Space bundles normality and the T₁ separation axiom. -/
theorem joint :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T4Space X ∧ Cardinal.mk X = Cardinal.continuum ∧
      ParaLindelof X ∧ ¬ CountablyParacompact X ∧
      ∃ f : X → ℝ, Continuous f ∧ Function.Injective f := by
  obtain ⟨d,_⟩ := labeledSpace
  exact ⟨Point d,inferInstance,inferInstance,continuum d,refinement,
    notCountablyParacompact d,Point.t,label_cont,label_inj⟩

end Dowker.Paper
