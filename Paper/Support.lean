module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Selection

@[expose] public section

/-!
# The common support in §4

The countable budget and the prescription of the column are adapted from
BothLayers.realize and BothLayers.scenarioExists in RealParaDowker
(Goldbach PR 14950). Here we keep the quantitative conclusion on the very
same support used in the transfer, for any countable closed starting pair.
-/

noncomputable section
open Set MeasureTheory BothLayers
open scoped Classical ENNReal
open ParaLayers (Tag Pt)
open BernsteinLayers (μ mass finiteμ)
attribute [local instance] BothLayers.tagOrder BothLayers.tagWf

namespace Dowker.Paper

/-- At most two units are lost from the original three. The complement
of the support is null for the *restricted* measure, not necessarily for μ. -/
theorem supportMass {D : Set ℝ} (hm : μ D ≤ 2) :
    1 ≤ μ (μ.restrict Dᶜ).support := by
  let ν := μ.restrict Dᶜ
  have full : μ Dᶜ ≤ μ ν.support := by
    calc
      μ Dᶜ = ν univ := by simp only [ν,Measure.restrict_apply_univ]
      _ = ν (ν.support ∪ ν.supportᶜ) := by rw [union_compl_self]
      _ ≤ ν ν.support + ν ν.supportᶜ := measure_union_le _ _
      _ = ν ν.support := by rw [Measure.measure_compl_support,add_zero]
      _ ≤ μ ν.support := Measure.restrict_le_self _
  apply ENNReal.le_of_add_le_add_left (a := 2) (by norm_num)
  calc
    (2 : ℝ≥0∞) + 1 = μ univ := by rw [mass]; norm_num
    _ = μ (D ∪ Dᶜ) := by rw [union_compl_self]
    _ ≤ μ D + μ Dᶜ := measure_union_le _ _
    _ ≤ 2 + μ ν.support := add_le_add hm full

/-- The support carries positive μ-mass in every open neighborhood of
each of its points, and lies outside the entire open exceptional set. -/
theorem commonSupport {D : Set ℝ} (ho : IsOpen D) (hm : μ D ≤ 2) :
    ∃ C : Reservoir, C.C = (μ.restrict Dᶜ).support ∧ C.C ⊆ Dᶜ ∧ 1 ≤ μ C.C := by
  let ν := μ.restrict Dᶜ
  have sub : ν.support ⊆ Dᶜ :=
    Measure.support_subset_of_isClosed ho.isClosed_compl (ae_restrict_mem ho.measurableSet.compl)
  have h : 1 ≤ μ ν.support := supportMass hm
  refine ⟨⟨ν.support,Measure.isClosed_support,ne_of_gt (lt_of_lt_of_le zero_lt_one h),?_⟩,
    rfl,sub,h⟩
  intro z hz U hU hu hn
  apply (Measure.mem_support_iff_forall z |>.mp hz U (hU.mem_nhds hu)).ne'
  have hi : ν (U ∩ ν.support) = 0 :=
    le_antisymm ((Measure.restrict_le_self _).trans hn.le) bot_le
  have hu' : U ⊆ (U ∩ ν.support) ∪ ν.supportᶜ := by
    intro x hx
    by_cases hh : x ∈ ν.support
    · exact Or.inl ⟨hx,hh⟩
    · exact Or.inr hh
  exact measure_mono_null hu' (measure_union_null hi Measure.measure_compl_support)

/-- Every fiber meets every nonempty relatively open part of the support. -/
theorem fiberDense (a : Cloth) (b : ℝ) (n : ℕ) (C : Reservoir) :
    closure (a.A b n ∩ C.C) = C.C := by
  refine Subset.antisymm (closure_minimal inter_subset_right C.closed) ?_
  intro z hz
  apply mem_closure_iff.mpr
  intro U hU hu
  obtain ⟨s,⟨hs,hc⟩,ha⟩ := a.full b n _ (hU.measurableSet.inter C.closed.measurableSet)
    (C.thick z hz U hU hu)
  exact ⟨s,hs,ha,hc⟩

private lemma prescribe (d : Data) (S : Set Tag) (hS : S.Countable)
    (r : Tag → Option Bool × BothLayers.Small Pt) :
    ∃ b : ℝ, ∃ C : Reservoir, 1 ≤ μ C.C ∧ ∀ t ∈ S,
      (d.u b t).1 = r t ∧ ∀ n, ∀ z ∈ C.C, z ∉ erosion d b t n := by
  let _ := hS.toEncodable
  let k (t : Tag) (n : ℕ) :=
    if h : t ∈ S then Encodable.encode ((⟨t,h⟩ : S),n) else 0
  obtain ⟨b,hb⟩ := d.good S hS (fun t => (r t,k t))
  let E (i : S × ℕ) := erosion d b i.1 i.2
  have ho : IsOpen (⋃ i, E i) := isOpen_iUnion fun i => (erosionFacts d b i.1 i.2).1
  have hm : μ (⋃ i, E i) ≤ 2 := by
    refine (measure_iUnion_le _).trans ((tsum_le_tsum ?_).trans
      (ENNReal.tsum_geometric_two_encode_le_two (ι := S × ℕ)))
    intro i
    have h := (erosionFacts d b i.1 i.2).2
    rw [hb i.1 i.1.2] at h
    simpa only [k,dite_eq_left i.1.2,E] using h
  obtain ⟨C,_,hC,hμ⟩ := commonSupport ho hm
  exact ⟨b,C,hμ,fun t ht => ⟨congrArg Prod.fst (hb t ht),
    fun n z hz he => hC hz (mem_iUnion.mpr ⟨(⟨t,ht⟩,n),he⟩)⟩⟩

/-- Simultaneous prescriptions, with the promised bound on the support.
The archive schedules even internal winning queries beyond those needed for
Lemma 3.5. Requiring disjointness for this larger family suffices. -/
theorem scenario (w : Work) {M : Pool} (hM : M.Countable) (hc : ClosedPool w M)
    (seed : Tag.mk ∅ ∈ tags M) :
    ∃ D : Scenario w M, 1 ≤ μ D.C.C ∧
      Pairwise (fun i k => Disjoint (extras w i.val (D.r i)) (extras w k.val (D.r k))) := by
  have := actorCount w hM
  obtain ⟨T,r,hr,hu⟩ := chooseReps w hM (fun i : Actor w M => i.val)
    (fun i => i.2.1) (fun i => i.2.2)
  let B (t : Tag) : Option Bool × BothLayers.Small Pt := (none,⟨_,pointCount (T.small t)⟩)
  let ex (t : Tag) := ∃ i, t ∈ extras w i.val (r i)
  let config (t : Tag) := if h : ex t then special w h.choose.val (r h.choose) t else B t
  let g (i : Actor w M) := w.cmd i.val.job i.val.n (r i)
  let S := tags M ∪ ⋃ i, (↑(g i).keys : Set Tag) ∪ idx '' (g i).tr.mask
  have hs : S.Countable := (tagCount hM).union (countable_iUnion fun i =>
    (g i).keys.countable_toSet.union ((g i).tr.fm.countable.image _))
  obtain ⟨b,C,hμ,hb⟩ := prescribe w.toData S hs config
  have hk (i : Actor w M) (t : Tag) (ht : t ∈ (g i).keys) : t ∈ S :=
    Or.inr (mem_iUnion.mpr ⟨i,Or.inl ht⟩)
  refine ⟨⟨T,hc,seed,r,hr,b,C,?_,?_,?_,?_,?_⟩,hμ,?_⟩
  · intro t ht
    have hn : ¬ ex t := fun ⟨i,h⟩ => (hr i).2.2.2 t h ht
    unfold owners
    rw [(hb t (Or.inl ht)).1,show config t = B t from dite_eq_right hn]
    exact ⟨rfl,rfl⟩
  · intro i t ht
    have h : ex t := ⟨i,ht⟩
    rw [(hb t (hk i t ht.1)).1]
    unfold config
    rw [dite_eq_left h,hu _ _ _ h.choose_spec ht]
  · exact fun t ht n => (hb t (Or.inl ht)).2 (n+1)
  · exact fun i t ht n => (hb t (hk i t (Finset.mem_union_left _ ht))).2 (n+1)
  · intro i p hp s hs
    rw [← erosionMask w.toData]
    exact (hb (idx p) (Or.inr (mem_iUnion.mpr ⟨i,Or.inr (mem_image_of_mem _ hp)⟩))).2 0 s hs
  · exact fun i k h => Set.disjoint_left.mpr (fun _ x y => h (hu i k _ x y))

end Dowker.Paper
