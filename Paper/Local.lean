module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Conjectures.BookProblems.RealParaDowker

@[expose] public section

/-!
# Real labels, intervals and prepared conditions

Companion to §§2–3 of *A Submetrizable Para-Lindelöf Dowker Space*.
The interval argument and the finite joins below refine `BothLayers.patch` and
`BothLayers.prepare` from the archived RealParaDowker proof (Goldbach PR 14950).
In particular the endpoints of the closed intervals stay inside the given open set,
and preparation preserves the specific witness supplied by the caller.
-/

noncomputable section
open Set MeasureTheory BothLayers
open scoped Classical ENNReal
open ParaLayers (Tag Pt)
open BernsteinLayers (μ finiteμ joinReady)
attribute [local instance] BothLayers.tagOrder BothLayers.tagWf

namespace Dowker.Paper

/-- Equation (2). Disjointness, avoidance of rationals and the hitting property
are fields of `Cloth`. We additionally confine *every* label to the interval. -/
theorem boundedFibers : ∃ a : Cloth, ∀ i n, a.A i n ⊆ Icc (0 : ℝ) 3 \ rationals := by
  obtain ⟨a⟩ := clothExists
  let b : Cloth :=
    { A := fun i n => a.A i n ∩ Icc 0 3
      separate := fun h k => a.separate h.1 k.1
      clean := fun i n z h => a.clean i n z h.1
      full := by
        intro i n E hE hμ
        have hm : μ (E ∩ Icc 0 3) = μ E := by
          rw [BernsteinLayers.μ, Measure.restrict_apply (hE.inter measurableSet_Icc),
            Measure.restrict_apply hE, inter_assoc, inter_self]
        obtain ⟨z,⟨hz,hi⟩,ha⟩ := a.full i n _ (hE.inter measurableSet_Icc) (hm ▸ hμ)
        exact ⟨z,hz,ha,hi⟩ }
  exact ⟨b,fun i n z h => ⟨h.2,a.clean i n z h.1⟩⟩

/-- Lemma 2.1, including the containment of the *closed* set in V. -/
theorem clopenApproximation (V : Set ℝ) (hV : IsOpen V) (m : ℕ) :
    ∃ U F : Set ℝ, IsOpen U ∧ IsClosed F ∧ U ⊆ F ∧ F ⊆ V ∧
      F \ U ⊆ rationals ∧ μ (V \ F) ≤ (2⁻¹ : ℝ≥0∞) ^ m := by
  obtain ⟨K,hKV,hK,loss⟩ := hV.measurableSet.exists_isCompact_sdiff_lt
    (μ := μ) (ε := (2⁻¹ : ℝ≥0∞) ^ m) (measure_ne_top μ _)
    (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))
  have intervals (x : K) :
      ∃ p q : ℚ, x.val ∈ Ioo (p : ℝ) (q : ℝ) ∧ Icc (p : ℝ) (q : ℝ) ⊆ V := by
    obtain ⟨a,b,hx,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hV.mem_nhds (hKV x.2))
    obtain ⟨p,hp,hp'⟩ := exists_rat_btwn hx.1
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hx.2
    exact ⟨p,q,⟨hp',hq⟩,fun _ h => hsub ⟨hp.trans_le h.1,h.2.trans_lt hq'⟩⟩
  choose p q hit sub using intervals
  let U (x : K) := Ioo (p x : ℝ) (q x : ℝ)
  let F (x : K) := Icc (p x : ℝ) (q x : ℝ)
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover U (fun _ => isOpen_Ioo)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hit ⟨x,hx⟩⟩)
  have hUF : (⋃ i ∈ T, U i) ⊆ ⋃ i ∈ T, F i :=
    iUnion₂_mono fun _ _ => Ioo_subset_Icc_self
  refine ⟨_,_,isOpen_biUnion (fun _ _ => isOpen_Ioo),
    T.finite_toSet.isClosed_biUnion (f := F) (fun _ _ => isClosed_Icc),
    hUF,iUnion₂_subset (fun i _ => sub i),?_,
    (measure_mono (sdiff_subset_sdiff_right (hT.trans hUF))).trans loss.le⟩
  rintro z ⟨hz,hout⟩
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hz
  rcases h.1.eq_or_lt with e|l
  · exact ⟨p i,e⟩
  rcases h.2.eq_or_lt with e|r
  · exact ⟨q i,e.symm⟩
  exact (hout (mem_iUnion₂.mpr ⟨i,hi,l,r⟩)).elim

/-- On each irrational fiber the two traces coincide, as in Figure 1. -/
theorem equalTraces (a : Cloth) (x : Pt) {U F : Set ℝ} (hu : U ⊆ F)
    (hr : F \ U ⊆ rationals) : slice a x ∩ U = slice a x ∩ F := by
  refine Subset.antisymm (inter_subset_inter_right _ hu) ?_
  exact fun z h => ⟨h.1,Classical.byContradiction fun hn =>
    a.clean _ _ _ h.1 (hr ⟨h.2,hn⟩)⟩

variable (d : Data)

/-- Supply guards for a finite set of old tags. At each tag we use the
archived preparation theorem only on the earlier auxiliary condition. -/
private lemma guardFamily (j : Stage) (x : Pt) (z : ℝ) (hz : z ∈ slice d.a x)
    (H : Finset Tag) (hH : ∀ t ∈ H, (t : Stage) < j) :
    ∃ C g, safe d j x z H C g := by
  induction H using Finset.induction_on with
  | empty =>
    refine ⟨univ,Cmd.nil,isOpen_univ,mem_univ _,?_,?_,?_⟩ <;>
      simp [before,Cmd.nil,BernsteinLayers.Trace.ready,BernsteinLayers.vacant]
  | @insert t H _ ih =>
    have ht := hH t (Finset.mem_insert_self _ _)
    obtain ⟨D,k,hk⟩ := ih (fun _ h => hH _ (Finset.mem_insert_of_mem h))
    obtain ⟨i,hi,hv⟩ := d.witness t x z hz
    obtain ⟨C,g,⟨ho,hc,hb,hr,hg⟩,hq⟩ :=
      prepare d t x z hz _ ((d.valid t).2.2 i x z hz hv)
    obtain ⟨U,hu,hzU,hconst⟩ := d.constant t x z hz
    have hguard : safe d j x z {t} (C ∩ U) g := by
      refine ⟨ho.inter hu,⟨hc,hzU⟩,fun r h => (hb r h).trans ht,
        fun r h => inter_subset_left.trans (hr r h),?_⟩
      rintro r (h|h)
      · exact guardLift d (hg r (Or.inl h)) inter_subset_left fun _ _ h => h
      obtain rfl := (Finset.mem_singleton.mp h).symm
      refine ⟨fun s h e => hconst s h e.2,?_⟩
      intro y s hy he hn hl hp hh
      refine (d.take t y s hy hl ⟨i,hp.ge hi,?_⟩).trans hp
      exact hq _ _ hn hy he.1 ⟨hh.1,fun r h => hh.2 r h (WithTop.coe_lt_coe.mp (hb r h))⟩
    exact ⟨_,_,by simpa only [Finset.singleton_union] using safeBoth d hguard hk⟩

/-- Lemma 3.2. Start with this particular B and g. The new neighborhood is
B ∩ C and the new command is the componentwise union g.join h. -/
theorem prepareExtension (j : Stage) (x : Pt) (z : ℝ) (hz : z ∈ slice d.a x)
    (V : Layer) (B : Set ℝ) (g : Cmd) (hB : IsOpen B) (hzB : z ∈ B)
    (hg : before j g) (hr : g.tr.ready B x.1) (hv : triggers d.a d.u d.R g x z B V) :
    ∃ C h, safe d j x z ∅ (B ∩ C) (g.join h) ∧
      triggers d.a d.u d.R (g.join h) x z (B ∩ C) V := by
  obtain ⟨C,h,ho,hc,hb,ha,hs⟩ := guardFamily d j x z hz g.tags hg
  refine ⟨C,h,⟨hB.inter ho,⟨hzB,hc⟩,
    fun t ht => (Finset.mem_union.mp ht).elim (hg t) (hb t),joinReady hr ha,?_⟩,?_⟩
  · intro t ht
    have e := (Finset.mem_union.mp (ht.resolve_right (Finset.notMem_empty _))).symm
    exact guardLift d (hs t e) inter_subset_right (fun _ _ hp => (prefixBoth d hp).2)
  · exact fun y s hn hy he hp => hv y s hn hy he.1 (splitPass hp).1

end Dowker.Paper
