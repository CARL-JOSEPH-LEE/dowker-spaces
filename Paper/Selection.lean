module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Feasibility

@[expose] public section

/-!
# Reflection and simultaneous selection (§3)

Only the first two closure rules enter reflection. We express them as tests:
if a failure can occur, the pool contains a witness. This allows any choice
of witnesses and does not require extra closure for nonminimal tags.
The proofs use the conventions of RealParaDowker (Goldbach PR 14950).
-/

noncomputable section
open Set BothLayers
open scoped Classical
open ParaLayers (Tag Pt)
attribute [local instance] BothLayers.tagOrder BothLayers.tagWf

namespace Dowker.Paper
variable (w : Work)

/-- The allowed columns in a manuscript requirement are available. -/
def Requirement (q : Query) : Prop :=
  q.ordered ∧ ∀ b ∈ q.allowed, w.active q.job q.n b

def CanRespond (q : Query) (t : Tag) (Z : BothLayers.Small Tag) : Prop :=
  ∃ A : Gift, (∀ p ∈ A.tags, p ∉ Z.val) ∧
    ∀ L, Feasible w (restrictQuery w q t A L)

/-- Rule 1 at terminal and nonterminal queries, followed by rule 2.
In rule 2 the chosen limit and the resulting allowed set must both be internal. -/
structure ReflectionClosed (M : Pool) : Prop where
  terminal : ∀ q, inside M q → Requirement w q → q.roots = ∅ →
    (∀ Z : BothLayers.Small Tag, Z.val ⊆ tags M → terminalMove w q Z) →
      ∀ Z, terminalMove w q Z
  first : ∀ q, inside M q → Requirement w q → ∀ h : q.roots.Nonempty,
    (∀ Z : BothLayers.Small Tag, Z.val ⊆ tags M → CanRespond w q (q.roots.min' h) Z) →
      ∀ Z, CanRespond w q (q.roots.min' h) Z
  step : ∀ q, inside M q → Requirement w q → ∀ h : q.roots.Nonempty,
    ∀ A, supplied M A →
    (∀ L : BothLayers.Small Pt, L.val ⊆ points M →
      inside M (restrictQuery w q (q.roots.min' h) A L) →
      Feasible w (restrictQuery w q (q.roots.min' h) A L)) →
    ∀ L, Feasible w (restrictQuery w q (q.roots.min' h) A L)

private lemma successor (q : Query) (h : Requirement w q) (t : Tag) (A L) :
    Requirement w (restrictQuery w q t A L) :=
  ⟨fun r hr => h.1 r (Finset.mem_erase.mp hr).2,fun b hb => h.2 b hb.1⟩

/-- The archived countable closure satisfies both manuscript tests. -/
theorem closedRules {M : Pool} (hc : ClosedPool w M) : ReflectionClosed w M := by
  constructor
  · intro q hq _ _ f
    exact challenge_suffices _ (f _ (ClosedPool.terminal w hc hq))
  · intro q hq hr h f Z
    let t := q.roots.min' h
    have htn := hq.2.1 t (q.roots.min'_mem h)
    have e (A L) := feasible_iff_wins w _ (successor w q hr t A L).1
    have win : ∀ R, firstMove w q t R := by
      apply challenge_suffices
      obtain ⟨A,ha,hl⟩ := f _ (ClosedPool.first w hc hq htn)
      exact ⟨A,ha,fun L => (e A L).mp (hl L)⟩
    obtain ⟨A,ha,hl⟩ := win Z
    exact ⟨A,ha,fun L => (e A L).mpr (hl L)⟩
  · intro q hq hr h A ha f L
    let t := q.roots.min' h
    have htn := hq.2.1 t (q.roots.min'_mem h)
    have e (B) := feasible_iff_wins w _ (successor w q hr t A B).1
    obtain ⟨hB,hq'⟩ := ClosedPool.move w hc hq htn ha
    exact (e L).mpr (challenge_suffices (advance w q t A) ((e _).mp (f _ hB hq')) L)

/-- Lemma 3.4. Only tower entries indexed by H are used. No global extension
of the tower and no particular implementation of the closure are assumed. -/
theorem reflection (q : Query) (b : ℝ) (N : Pool) (T : Tag → Pool)
    (hr : Requirement w q) (hq : inside N q) (hc : ReflectionClosed w N)
    (hb : b ∈ q.allowed)
    (hp : ∀ p ∈ (w.cmd q.job q.n b).keys, p ∈ tags N → p ∈ q.fixed)
    (ht : ∀ t ∈ q.roots, ReflectionClosed w (T t))
    (hm : ∀ t ∈ q.roots, ∀ r ∈ q.roots, t ≤ r → T t ⊆ T r)
    (he : ∀ t ∈ q.roots, N ⊆ T t ∧ w.ov q.job q.n b t = points (T t)) :
    Feasible w q := by
  induction q using WellFounded.induction (measure (fun q : Query => q.roots.card)).wf
      generalizing N with
  | h q ih =>
    rw [Feasible]
    split
    · next hn =>
      let t := q.roots.min' hn
      have hmem : t ∈ q.roots := q.roots.min'_mem hn
      obtain ⟨sub,eq⟩ := he t hmem
      apply hc.first q hq hr hn
      intro Z hZ
      let E := (w.cmd q.job q.n b).keys.filter (fun p => p ∈ tags (T t) ∧ p ∉ q.fixed)
      let A : Gift := ⟨E,w.demand q.job q.n b t⟩
      have pay : supplied (T t) A := by
        refine ⟨fun _ hz => (Finset.mem_filter.mp hz).2.1,?_⟩
        intro p h
        rw [← eq]
        exact (Finset.mem_filter.mp h).2.1
      refine ⟨A,?_,?_⟩
      · intro p h hz
        obtain ⟨hk,_,hf⟩ := Finset.mem_filter.mp h
        exact hf (hp p hk (hZ hz))
      apply (ht t hmem).step q (inside_mono sub hq) hr hn A pay
      intro L hL hq'
      let r := restrictQuery w q t A L
      have smaller : r.roots.card < q.roots.card := Finset.card_erase_lt_of_mem hmem
      have old (s : Tag) (hs : s ∈ r.roots) := (Finset.mem_erase.mp hs).2
      refine ih r smaller (T t) (successor w q hr t A L) hq' (ht t hmem)
        ⟨hb,hL.trans eq.ge,fun _ h => h⟩ ?_ (fun s h => ht s (old s h))
        (fun s h u k => hm s (old s h) u (old u k)) ?_
      · intro p hk hp'
        by_cases hf : p ∈ q.fixed
        · exact Finset.mem_union_left _ hf
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk,hp',hf⟩)
      · intro s hs
        exact ⟨hm t hmem s (old s hs) (Finset.min'_le _ _ (old s hs)),(he s (old s hs)).2⟩
    · next hn =>
      apply hc.terminal q hq hr (Finset.not_nonempty_iff_eq_empty.mp hn)
      exact fun Z hZ => ⟨b,hb,fun p hk hz => hp p hk (hZ hz)⟩

/-- Index all feasible internal requirements, rather than a preselected list. -/
abbrev Index (M : Pool) := {q : Query // inside M q ∧ Requirement w q ∧ Feasible w q}

/-- Lemma 3.5. One tower and a simultaneous choice for every feasible internal
requirement. The ordinary terminal point, both inclusions in (11) and the
two disjointness conditions are included in the conclusion. -/
theorem simultaneousSelection {M : Pool} (hM : M.Countable) :
    ∃ T : Tower w M, ∃ a : Index w M → ℝ,
      (∀ i, a i ∈ i.val.allowed ∧
        (∀ t : Tag, i.val.job = t → upper i.val.n (a i) ∈ points (T.atTag t)) ∧
        (∀ t ∈ i.val.roots,
          (↑(w.demand i.val.job i.val.n (a i) t) : Set Pt) ⊆ points (T.atTag t) ∧
          points (T.atTag t) ⊆ w.ov i.val.job i.val.n (a i) t) ∧
        Disjoint (extras w i.val (a i)) (tags M)) ∧
      Pairwise (fun i k => Disjoint (extras w i.val (a i)) (extras w k.val (a k))) := by
  let _ : Countable (Index w M) :=
    ((insideCount hM).mono (fun _ h => h.1) :
      {q | inside M q ∧ Requirement w q ∧ Feasible w q}.Countable).to_subtype
  obtain ⟨T,a,ha,disj⟩ := chooseReps w hM (fun i : Index w M => i.val)
    (fun i => i.2.1) (fun i => (feasible_iff_wins w _ i.2.2.1.1).mp i.2.2.2)
  refine ⟨T,a,?_,fun i k h => Set.disjoint_left.mpr (fun _ x y => h (disj i k _ x y))⟩
  intro i
  obtain ⟨mem,pt,cmp,off⟩ := ha i
  exact ⟨mem,pt,fun t ht => ⟨fun p hp => (cmp t ht).2 p hp,(cmp t ht).1⟩,
    Set.disjoint_left.mpr (fun p h => off p h)⟩

end Dowker.Paper
