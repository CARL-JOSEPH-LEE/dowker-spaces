module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Conjectures.BookProblems.RealParaDowker

@[expose] public section

/-!
# The two descriptions of feasibility

Definition 3.3 uses finite recursion. RealParaDowker uses a strategy whose
response cannot see the limit at the current tag. To pass from a strategy
to the recursion, freeze the first move *before* considering any such limit.
The converse reuses the archived terminalWins and firstWins.
-/

noncomputable section
open Set BothLayers
open scoped Classical
open ParaLayers (Tag Pt)
attribute [local instance] BothLayers.tagOrder BothLayers.tagWf

namespace Dowker.Paper
variable (w : Work)

/-- Definition 3.3, equations (8) and (9). A gift is the pair of finite sets
(E,J). The successor uses exactly W', H' and S' from (9). -/
def Feasible (q : Query) : Prop :=
  if h : q.roots.Nonempty then
    ∀ Z : BothLayers.Small Tag, ∃ A : Gift, (∀ e ∈ A.tags, e ∉ Z.val) ∧
      ∀ L : BothLayers.Small Pt, Feasible (restrictQuery w q (q.roots.min' h) A L)
  else ∀ Z, terminalMove w q Z
termination_by q.roots.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (q.roots.min'_mem h)

private theorem winsTerminal (q : Query) (hw : Wins w q) :
    ∀ Z, terminalMove w q Z := by
  obtain ⟨f,_,hf⟩ := hw
  intro Z
  obtain ⟨avoid,a,ha,_,cover,_⟩ := hf (fun _ => Z) (fun _ => default)
  refine ⟨a,ha,?_⟩
  intro p hp hZ
  rcases cover p hp with h|⟨s,hs,h⟩
  · exact h
  · exact (avoid s hs p h hZ).elim

/-- Delete the least tag by fixing the entire earlier history. Only the
current forbidden set may influence A. All later forbidden sets and limits
are still chosen freely in the residual game. -/
private theorem winsFirst (q : Query) (ho : q.ordered) (t : Tag) (ht : t ∈ q.roots)
    (hm : ∀ r ∈ q.roots, t ≤ r) (hw : Wins w q) :
    ∀ Z, firstMove w q t Z := by
  obtain ⟨f,hf,win⟩ := hw
  intro Z
  let A := f (fun _ => Z) (fun _ => default) t
  have atT : q.active t := Or.inr ⟨t,ht,rfl⟩
  refine ⟨A,(win (fun _ => Z) (fun _ => default)).1 t atT,?_⟩
  intro B
  let q' := restrictQuery w q t A B
  let fixZ (R : Threat) : Threat := fun s => if s ≤ (t : Stage) then Z else R s
  let fixL (L : Limit) : Limit := fun r => if r < t then default else if r = t then B else L r
  let g : Strategy := fun R L => f (fixZ R) (fixL L)
  have first (R L) : g R L t = A := by
    apply hf t atT
    · intro s hs
      exact ite_eq_left hs
    · intro r hr
      -- The current limit B is not visible, and older limits must be fixed
      -- independently of B too. Only the t entry will be used in success.
      exact ite_eq_left (WithTop.coe_lt_coe.mp hr)
  have later {s : Stage} (hs : q'.active s) : q.active s ∧ (t : Stage) < s := by
    rcases hs with rfl|⟨r,hr,rfl⟩
    · exact ⟨Or.inl rfl,ho t ht⟩
    · obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hr
      exact ⟨Or.inr ⟨r,hmem,rfl⟩,WithTop.coe_lt_coe.mpr (lt_of_le_of_ne (hm r hmem) hne.symm)⟩
  refine ⟨g,?_,?_⟩
  · intro s hs R L R' L' hR hL
    apply hf s (later hs).1
    · intro r hr
      simp only [fixZ,hR r hr]
    · intro r hr
      simp only [fixL,hL r hr]
  intro R L
  obtain ⟨avoid,a,ha,hpt,cover,cmp⟩ := win (fixZ R) (fixL L)
  have hfirst := first R L
  have htCmp : (fixL L t).val ⊆ w.ov q.job q.n a t ∧
      w.demand q.job q.n a t ⊆ (g R L t).points := cmp t ht
  rw [hfirst] at htCmp
  refine ⟨?_,a,⟨ha,?_,htCmp.2⟩,hpt,?_,?_⟩
  · intro s hs e he
    simpa only [fixZ,ite_eq_right (later hs).2.not_ge] using avoid s (later hs).1 e he
  · simpa only [fixL,lt_self_iff_false,ite_false,ite_true] using htCmp.1
  · intro p hp
    rcases cover p hp with h|⟨s,hs,he⟩
    · exact Or.inl (Finset.mem_union_left _ h)
    by_cases h : s = (t : Stage)
    · subst s
      exact Or.inl (Finset.mem_union_right _ (hfirst ▸ (show p ∈ (g R L t).tags from he)))
    refine Or.inr ⟨s,?_,he⟩
    rcases hs with e|⟨r,hr,rfl⟩
    · exact Or.inl e
    · exact Or.inr ⟨r,Finset.mem_erase.mpr
        ⟨fun e => h (congrArg (fun x : Tag => (x : Stage)) e),hr⟩,rfl⟩
  · intro r hr
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hr
    have hl : t < r := lt_of_le_of_ne (hm r hmem) hne.symm
    exact ⟨by simpa only [fixL,ite_eq_right hl.not_gt,ite_eq_right hne,restrictQuery] using (cmp r hmem).1,(cmp r hmem).2⟩

/-- The manuscript recursion and the archived global strategy agree on
every ordered query, including successors outside the original pool. -/
theorem feasible_iff_wins (q : Query) (ho : q.ordered) :
    Feasible w q ↔ Wins w q := by
  induction q using WellFounded.induction (measure (fun q : Query => q.roots.card)).wf with
  | h q ih =>
    rw [Feasible]
    split
    · next hn =>
      let t := q.roots.min' hn
      have ht : t ∈ q.roots := q.roots.min'_mem hn
      have hm : ∀ r ∈ q.roots, t ≤ r := fun _ h => Finset.min'_le _ _ h
      have nextIff (A L) :
          Feasible w (restrictQuery w q t A L) ↔ Wins w (restrictQuery w q t A L) :=
        ih _ (show (q.roots.erase t).card < q.roots.card from Finset.card_erase_lt_of_mem ht)
          (fun r hr => ho r (Finset.mem_erase.mp hr).2)
      constructor
      · intro h
        apply firstWins w q ho t ht hm
        intro Z
        obtain ⟨A,hA,hL⟩ := h Z
        exact ⟨A,hA,fun L => (nextIff A L).mp (hL L)⟩
      · intro h Z
        obtain ⟨A,hA,hL⟩ := winsFirst w q ho t ht hm h Z
        exact ⟨A,hA,fun L => (nextIff A L).mpr (hL L)⟩
    · next he =>
      have hem := Finset.not_nonempty_iff_eq_empty.mp he
      exact ⟨terminalWins w q hem,winsTerminal w q⟩

end Dowker.Paper
