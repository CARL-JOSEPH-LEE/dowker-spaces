module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Local
public import Paper.Support

@[expose] public section

/-!
# Transfer with a certified representative (§4)

Refinements of Work.activate, runJob, realized and meetTails from
RealParaDowker (Goldbach PR 14950). We retain the identity of the actual
representative, use the recursion of §3, and expose the Borel null sets
in the last step of the proof.
-/

noncomputable section
open Set MeasureTheory BothLayers
open scoped Classical
open ParaLayers (Tag Pt)
open BernsteinLayers (μ Basic basicOpen getBasic turn)

attribute [local instance] BothLayers.tagOrder BothLayers.tagWf

namespace Dowker.Paper
variable (w : Work) {M : Pool}

private lemma available (j : Stage) (N n : ℕ) (b z : ℝ) (hz : z ∈ w.a.A b (n+1))
    (ht : j = ⊤ → z ∈ w.G N (b,n+1)) :
    ∃ B : Basic, z ∈ (B : Set ℝ) ∧ w.active j (N,n,B) b := by
  let x : Pt := (b,n+1)
  let V : Layer := WithTop.recTopCoe (w.G N) (fun t => w.H t x) j
  have hp : sends w.a w.u w.R j V x z := by
    unfold V
    induction j using WithTop.recTopCoe with
    | top => exact w.send N x z hz (ht rfl)
    | coe t => exact (w.valid t).2.2 x x z hz ((w.valid t).2.1 x hz)
  obtain ⟨U,hU,hzU,f,hf,hrf,hvf⟩ := hp
  obtain ⟨D,k,⟨ho,hzC,hb,hr,hg⟩,hq⟩ :=
    prepareExtension w.toData j x z hz V U f hU hzU hf hrf hvf
  let g := f.join k
  obtain ⟨B,hzB,hBC⟩ := getBasic ho hzC
  refine ⟨B,hzB,⟨z,g⟩,hz,⟨basicOpen _,hzB,hb,fun q h => hBC.trans (hr q h),?_⟩,?_⟩
  · exact fun t h => guardLift w.toData (hg t h) hBC fun _ _ hp => hp
  · exact fun y s h h' e p => hq y s h h' (hBC e) p

/-- The terminal point at a nonfinal stage is paid for by this same actor.
The actor's requirement uses the chosen witness in the basic neighborhood,
which need not be the original label z. -/
private lemma chosenTransfer (D : Scenario w M) (j : Stage) (hj : j ∈ stages M)
    (k : Pattern) (z : ℝ) (hz : z ∈ w.a.A D.b (k.2.1+1)) (hzC : z ∈ D.C.C)
    (hzB : z ∈ (k.2.2 : Set ℝ)) (hb : w.active j k D.b)
    (prev : ∀ t ∈ tags M, (t : Stage) < j → ∀ n, Holds w D t n) :
    ∃ i : Actor w M, i.val.job = j ∧ i.val.n = k ∧
      Requirement w i.val ∧ Feasible w i.val ∧
      (∀ t : Tag, j = t → upper k (D.r i) ∈ points (D.T.atTag t)) ∧
      ∀ s ∈ w.a.A D.b k.2.1, s ∈ D.C.C → s ∈ (k.2.2 : Set ℝ) →
        s ∈ w.goal j k (D.r i) (D.b,k.2.1) := by
  let g := w.cmd j k D.b
  let H := g.tags.filter fun t => t ∈ tags M
  let S := g.keys.filter fun t => t ∈ tags M
  have hH (t : Tag) (ht : t ∈ H) : t ∈ tags M := (Finset.mem_filter.mp ht).2
  have hS (t : Tag) (ht : t ∈ S) : t ∈ tags M := (Finset.mem_filter.mp ht).2
  have beforeH (t : Tag) (ht : t ∈ H) : (t : Stage) < j :=
    (w.cmdSpec hb).2.1.2.2.1 t (Finset.mem_filter.mp ht).1
  let q := rootQuery w j k (color S g) H S
  have hq : inside M q := rootInside w D.closed D.seed hj _ _ hH hS
  have ready : D.b ∈ q.allowed :=
    ⟨hb,rfl,fun t ht hg => Finset.mem_filter.mpr ⟨hg,hS t ht⟩⟩
  have hrq : Requirement w q := ⟨beforeH,fun _ h => h.1⟩
  have feas : Feasible w q := by
    refine reflection w q D.b M D.T.atTag hrq hq (closedRules w D.closed) ready
      (fun _ hk hm => Finset.mem_filter.mpr ⟨hk,hm⟩)
      (fun t _ => closedRules w (D.T.closed t)) (fun _ _ _ _ h => D.T.mono h)
      (fun t ht => ⟨D.T.base _,?_⟩)
    have he := ((w.cmdSpec hb).2.1.2.2.2.2 t
      (Or.inl (Finset.mem_filter.mp ht).1)).1 z hz hzB
    exact he.symm.trans (prev t (hH t ht) (beforeH t ht) _ z hz hzC)
  let i : Actor w M := ⟨q,hq,(feasible_iff_wins w q beforeH).mp feas⟩
  let a := D.r i
  obtain ⟨ha,hr,hw,_⟩ := D.paidRep i
  have active : w.active j k a := ha.1
  refine ⟨i,rfl,rfl,hrq,feas,hr,?_⟩
  intro s hs hsC hsB
  refine honor w active hs hsB ⟨?_,?_⟩ (fun t ht => D.keeps i t ht _ s hsC) ?_
  · rintro ⟨p,v⟩ hp
    change s ∈ (turn (cuts w.u) p D.b).side v
    unfold turn cuts
    dsimp only
    by_cases h : idx p ∈ S
    · have hp' : (p,v) ∈ g.tr.sign := copied ha.2.1 hp h
      rw [(D.copies _ (hS _ h)).1]
      exact (w.cmdSpec hb).2.1.2.2.2.1 (p,v) hp' hsB
    · have hi : idx p ∈ extras w i.val a :=
        ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(p,v),(Set.Finite.mem_toFinset _).mpr hp,rfl⟩),h⟩
      have he : (w.u D.b (idx p)).1.1 = some v := by
        rw [D.forces i _ hi]
        exact congrArg some
          (assigned (w.cmdSpec active).2.1.2.2.2.1 ⟨z,hzB⟩ hp)
      rw [he]
      exact (rfl : v = v)
  · exact fun p hp => D.masks i p hp s hsC
  · intro t ht
    by_cases h : t ∈ S
    · have h' : t ∈ H := ha.2.2 t h ht
      have eq := prev t (hH t h') (beforeH t h') _ s hs hsC
      obtain ⟨hsub,hd⟩ := hw t h'
      exact Or.inr ⟨eq.le.trans hsub,fun p hp => eq.ge (hd p hp)⟩
    · have hi : t ∈ extras w i.val a := ⟨Finset.mem_union_left _ ht,h⟩
      exact Or.inl (congrArg (fun v => v.2.val) (D.forces i t hi))

/-- Lemma 4.1, including (13) and membership of the ordinary upper
point in L_j. At an ordinary stage N is immaterial and may be set to zero. -/
theorem transfer (D : Scenario w M) (j : Stage) (hj : j ∈ stages M)
    (N n : ℕ) (z : ℝ) (hz : z ∈ w.a.A D.b (n+1)) (hzC : z ∈ D.C.C)
    (top : j = ⊤ → z ∈ w.G N (D.b,n+1))
    (prev : ∀ t ∈ tags M, (t : Stage) < j → ∀ m, Holds w D t m) :
    ∃ B : Basic, z ∈ (B : Set ℝ) ∧ ∃ i : Actor w M,
      i.val.job = j ∧ i.val.n = (N,n,B) ∧ Requirement w i.val ∧ Feasible w i.val ∧
      (∀ t : Tag, j = t → upper (N,n,B) (D.r i) ∈ points (D.T.atTag t)) ∧
      w.a.A D.b n ∩ (B : Set ℝ) ∩ D.C.C ⊆ w.goal j (N,n,B) (D.r i) (D.b,n) := by
  obtain ⟨B,hB,hb⟩ := available w j N n D.b z hz top
  obtain ⟨i,hj',hk,hr,hf,hx,hs⟩ :=
    chosenTransfer w D j hj (N,n,B) z hz hzC hB hb prev
  exact ⟨B,hB,i,hj',hk,hr,hf,hx,fun _ h => hs _ h.1.1 h.2 h.1.2⟩

/-- Equation (12), by induction on the ordinary tag. Both uses of density
are made on the same support, at heights n + 1 and n respectively. -/
theorem constancy (D : Scenario w M) (t : Tag) (ht : t ∈ tags M) (n : ℕ) :
    Holds w D t n := by
  induction t using WellFoundedLT.induction generalizing n with
  | ind t ih =>
    intro s hs hsC
    obtain ⟨U,hU,hsU,he⟩ := w.constant t (D.b,n) s hs
    have near (m : ℕ) {x : ℝ} (hx : x ∈ D.C.C) :
        x ∈ closure (w.a.A D.b m ∩ D.C.C) := by rwa [fiberDense]
    obtain ⟨z,hzU,hz,hzC⟩ := mem_closure_iff.mp (near (n+1) hsC) U hU hsU
    obtain ⟨B,hzB,i,_,_,_,_,hpt,hdown⟩ :=
      transfer w D t (stageKey.mpr ht) 0 n z hz hzC (fun h => (WithTop.coe_ne_top h).elim)
        (fun r hr lt => ih r (WithTop.coe_lt_coe.mp lt) hr)
    obtain ⟨r,⟨hrU,hrB⟩,hr,hrC⟩ :=
      mem_closure_iff.mp (near n hzC) _ (hU.inter (basicOpen B)) ⟨hzU,hzB⟩
    have eq := (D.copies t ht).2
    exact (he r hr hrU).symm.trans ((w.take t (D.b,n) r hr (D.ground t ht n r hrC)
      ⟨upper (0,n,B) (D.r i),eq.ge (hpt t rfl),hdown ⟨⟨hr,hrB⟩,hrC⟩⟩).trans eq)

/-- C_{N,n}. We take closure in ℝ before measuring anything. -/
def missedClosure (D : Scenario w M) (N n : ℕ) : Set ℝ :=
  closure {z | z ∈ w.a.A D.b n ∧ z ∈ D.C.C ∧ z ∉ w.G N (D.b,n)}

/-- The null-difference statement is unconditional in N and n. -/
theorem nullDifference (D : Scenario w M) (N n : ℕ) :
    μ (missedClosure w D N n \ missedClosure w D N (n+1)) = 0 := by
  by_contra h
  have mc (k : ℕ) : MeasurableSet (missedClosure w D N k) := isClosed_closure.measurableSet
  obtain ⟨z,⟨hz,hout⟩,ha⟩ := w.a.full D.b (n+1) _ ((mc n).diff (mc (n+1))) h
  have sub : missedClosure w D N n ⊆ D.C.C :=
    closure_minimal (fun _ e => e.2.1) D.C.closed
  have hc := sub hz
  have hg : z ∈ w.G N (D.b,n+1) :=
    Classical.byContradiction fun e => hout (subset_closure ⟨ha,hc,e⟩)
  obtain ⟨B,hB,_,_,_,_,_,_,down⟩ :=
    transfer w D ⊤ (Or.inl rfl) N n z ha hc (fun _ => hg) (fun t ht _ => constancy w D t ht)
  obtain ⟨s,hs,hsa,hsc,hsm⟩ := mem_closure_iff.mp hz _ (basicOpen B) hB
  exact hsm (down ⟨⟨hsa,hs⟩,hsc⟩)

/-- Downward induction from the known tail, with a null bound at each level. -/
theorem nullMissed (D : Scenario w M) (N n : ℕ)
    (ht : ∀ x : Pt, N ≤ x.2 → slice w.a x ⊆ w.G N x) :
    μ (missedClosure w D N n) = 0 := by
  suffices ∀ j k : ℕ, N ≤ k + j → μ (missedClosure w D N k) = 0 from this N n (by omega)
  intro j
  induction j with
  | zero =>
    intro k e
    have empty : {z | z ∈ w.a.A D.b k ∧ z ∈ D.C.C ∧ z ∉ w.G N (D.b,k)} = ∅ := by
      refine eq_empty_of_forall_notMem fun z h => ?_
      exact h.2.2 (ht (D.b,k) (by dsimp; omega) h.1)
    simp [missedClosure,empty]
  | succ j ih =>
    intro k e
    have h := nullDifference w D N k
    rwa [measure_sdiff_null (ih (k+1) (by omega))] at h

/-- Equation (1) with an explicit witness at level zero on the common support. -/
theorem meetAtZero (D : Scenario w M)
    (ht : ∀ N x, N ≤ x.2 → slice w.a x ⊆ w.G N x) :
    ∃ s ∈ w.a.A D.b 0, s ∈ D.C.C ∧ ∀ N, s ∈ w.G N (D.b,0) := by
  let C := ⋃ N, missedClosure w D N 0
  have hc : MeasurableSet C := MeasurableSet.iUnion fun _ => isClosed_closure.measurableSet
  have hn : μ C = 0 := measure_iUnion_null fun N => nullMissed w D N 0 (ht N)
  obtain ⟨s,⟨hs,hout⟩,ha⟩ := w.a.full D.b 0 _ (D.C.closed.measurableSet.diff hc)
    (by rw [measure_sdiff_null hn]; exact D.C.massPos)
  refine ⟨s,ha,hs,fun N => ?_⟩
  by_contra h
  exact hout (mem_iUnion.mpr ⟨N,subset_closure ⟨ha,hs,h⟩⟩)

end Dowker.Paper
