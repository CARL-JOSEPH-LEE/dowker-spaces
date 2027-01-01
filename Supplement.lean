module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Conjectures.BookProblems.RealParaDowker

@[expose] public section

/- Supplement to the Chinese manuscript. Adapted from BothLayers.meetTails
   and geometryExists in RealParaDowker.lean, from the original Goldbach proof.
   https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/14950
   Does not change the original library or its archived statements. -/
noncomputable section
open Set MeasureTheory TopologicalSpace
open BernsteinLayers (μ finiteμ basicOpen)
namespace BothLayers

theorem compactWitness (w : Work) {M : Pool} (D : Scenario w M)
    (ht : ∀ N x, N ≤ x.2 → slice w.a x ⊆ w.G N x) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Icc 0 3 ∧ μ K ≠ 0 ∧
      ∀ n z, z ∈ w.a.A D.b n → z ∈ K → ∀ N, z ∈ w.G N (D.b,n) := by
  let missed (N n : ℕ) : Set ℝ :=
    {z | z ∈ w.a.A D.b n ∧ z ∈ D.C.C ∧ z ∉ w.G N (D.b,n)}
  let C (N n : ℕ) := closure (missed N n)
  have mc (N n : ℕ) : MeasurableSet (C N n) := isClosed_closure.measurableSet
  have nullDiff (N n : ℕ) : μ (C N n \ C N (n+1)) = 0 := by
    by_contra h
    obtain ⟨z,⟨hz,hout⟩,ha⟩ := w.a.full D.b (n+1) _ ((mc N n).diff (mc N (n+1))) h
    have hc : z ∈ D.C.C :=
      closure_minimal (s := missed N n) (fun _ e => e.2.1) D.C.closed hz
    have hg : z ∈ w.G N (D.b,n+1) :=
      Classical.byContradiction fun e => hout (subset_closure ⟨ha,hc,e⟩)
    obtain ⟨B,hzB,hb⟩ := w.activate ⊤ N n D.b z ha (fun _ => hg)
    obtain ⟨a,_,hh⟩ := runJob w D ⊤ (Or.inl rfl) (N,n,B) z ha hc hzB hb
      (fun t ht _ => realized w D t ht)
    obtain ⟨s,hs,hsa,hsc,hsm⟩ := mem_closure_iff.mp hz _ (basicOpen B) hzB
    exact hsm (hh s hsa hsc hs)
  have vanish (N n : ℕ) : μ (C N n) = 0 := by
    suffices ∀ j k : ℕ, N ≤ k + j → μ (C N k) = 0 from this N n (by omega)
    intro j
    induction j with
    | zero =>
      intro k e
      have he : missed N k = ∅ := by
        refine eq_empty_of_forall_notMem fun t h => ?_
        exact h.2.2 (ht N (D.b,k) (by dsimp; omega) h.1)
      simp [C,he]
    | succ j ih =>
      intro k e
      have h := nullDiff N k
      rwa [measure_sdiff_null (ih (k+1) (by omega))] at h
  let A := D.C.C \ ⋃ N, ⋃ n, C N n
  have pos : μ A ≠ 0 := by
    unfold A
    rw [measure_sdiff_null (measure_iUnion_null (fun N => measure_iUnion_null (vanish N)))]
    exact D.C.massPos
  have mA : MeasurableSet A := D.C.closed.measurableSet.diff
    (MeasurableSet.iUnion (fun N => MeasurableSet.iUnion (mc N)))
  have mm : μ (A ∩ Icc 0 3) = μ A := by
    rw [BernsteinLayers.μ, Measure.restrict_apply (mA.inter measurableSet_Icc),
      Measure.restrict_apply mA, inter_assoc, inter_self]
  obtain ⟨K,hs,hK,hμ⟩ := (mA.inter measurableSet_Icc).exists_isCompact_sdiff_lt
    (μ := μ) (ε := μ A) (measure_ne_top μ _) pos
  refine ⟨K,hK,fun _ h => (hs h).2,?_,?_⟩
  · intro hn
    rw [measure_sdiff_null hn,mm] at hμ
    exact (lt_irrefl _ hμ)
  · intro n z ha hz N
    by_contra hn
    exact (hs hz).1.2 (mem_iUnion.mpr ⟨N,mem_iUnion.mpr
      ⟨n,subset_closure ⟨ha,(hs hz).1.1,hn⟩⟩⟩)

open _root_.BothLayers.Geometry in
theorem commonCompact :
    ∃ d : Geometry, ∀ G : ℕ → Set (Point d), (∀ n, IsOpen (G n)) →
      (∀ n (p : Point d), n ≤ p.level → p ∈ G n) →
        ∃ b : ℝ, ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Icc 0 3 ∧ μ K ≠ 0 ∧
          ∀ n z (ha : z ∈ d.a.A b n), z ∈ K → ∀ N, (⟨b,n,z,ha⟩ : Point d) ∈ G N := by
  obtain ⟨a⟩ := clothExists
  obtain ⟨u,hu⟩ := coding
  obtain ⟨R,hR⟩ := ownersExist a u
  let d : Data := ⟨a,u,R,hu,hR⟩
  let g : Geometry := ⟨a,u,R,d.countable,d.constant,d.covering, by
    intro G hs ht
    let w : Work := ⟨d,G,hs⟩
    obtain ⟨M,⟨D⟩⟩ := scenarioExists w
    exact meetTails w D ht⟩
  refine ⟨g,?_⟩
  intro G hG ht
  let w : Work := ⟨d,fun n => window (G n),fun n => window_sends (hG n)⟩
  obtain ⟨M,⟨D⟩⟩ := scenarioExists w
  obtain ⟨K,hK,hi,hpos,h⟩ := compactWitness w D
    (fun n x hn z hz => (mem_window (hG n) ⟨x.1,x.2,z,hz⟩).mpr (ht n _ hn))
  exact ⟨D.b,K,hK,hi,hpos,fun n z ha hz N =>
    (mem_window (hG N) ⟨D.b,n,z,ha⟩).mp (h n z ha hz N)⟩

/- No point-finite open cover can refine the cover by initial levels. -/
open _root_.BothLayers.Geometry in
theorem noPointFinite (d : Geometry) (V : Set (Set (Point d)))
    (op : ∀ U ∈ V, IsOpen U) (cover : ∀ p, ∃ U ∈ V, p ∈ U)
    (refine : ∀ U ∈ V, ∃ n : ℕ, ∀ p ∈ U, p.level < n) :
    ¬ ∀ p, {U ∈ V | p ∈ U}.Finite := by
  classical
  intro finite
  have ranks (U : Set (Point d)) : ∃ n : ℕ, U ∈ V → ∀ p ∈ U, p.level < n := by
    by_cases h : U ∈ V
    · obtain ⟨n,hn⟩ := refine U h
      exact ⟨n,fun _ => hn⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose r hr using ranks
  let G (n : ℕ) := ⋃₀ {U ∈ V | n < r U}
  have hG (n : ℕ) : IsOpen (G n) := isOpen_sUnion (fun U h => op U h.1)
  have ht (n : ℕ) (p : Point d) (hn : n ≤ p.level) : p ∈ G n := by
    obtain ⟨U,hU,hp⟩ := cover p
    exact mem_sUnion.mpr ⟨U,⟨hU,lt_of_le_of_lt hn (hr U hU p hp)⟩,hp⟩
  obtain ⟨x,z,hz,h⟩ := d.tails (fun n => window (G n))
    (fun n => window_sends (hG n))
    (fun n x hn z hz => (mem_window (hG n) ⟨x.1,x.2,z,hz⟩).mpr (ht n _ hn))
  let p : Point d := ⟨x.1,x.2,z,hz⟩
  obtain ⟨m,hm⟩ := ((finite p).image r).bddAbove
  obtain ⟨U,⟨hU,lt⟩,hp⟩ := mem_sUnion.mp ((mem_window (hG m) p).mp (h m))
  exact (not_le_of_gt lt) (hm (mem_image_of_mem r (show U ∈ {U ∈ V | p ∈ U} from ⟨hU,hp⟩)))

end BothLayers
