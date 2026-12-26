import Formal.ClockResidentSymmetry
import Formal.ClockResidentRecall

/-! One-point observations, even with the whole amplitude vector,
cannot pick which neighbouring report was occupied. We grant both
additional hypotheses of motion and reversible state preservation in
the two moving examples. Doing nothing is a third completion. -/
noncomputable section
namespace ClockNetwork.Resident.Ring
open StillGround Finset
variable {n : ℕ} [NeZero n]

/-- The proposed previous mask is e a. The inverse gives its proposed
next mask. These are conventions local to the comparison of extensions. -/
def Direction (e : Mask n ≃ Mask n) := e = turn ∨ e = turn.symm

theorem two_orders (h : 2 ≤ n) (a : Mask n) (ha : Good a) (inside : bad a 0 = false) :
    ∃ (e : Mask n ≃ Mask n) (i j : Fin n), Direction e ∧
    Less a i ∧ More a j ∧ e a = link i a ∧ e.symm a = link j a := by
  obtain ⟨⟨i,hi,_⟩,⟨j,hj,_⟩⟩ := identify h a ha inside
  obtain ⟨k,hk⟩ := card_eq_one.mp ha
  have p := on_fault h a k hk
  obtain ⟨gi,ri⟩ := (compare a i).1.mp hi
  obtain ⟨gj,rj⟩ := (compare a j).2.mp hj
  have d : i ≠ j := by intro e; subst j; simp [ri] at rj
  rcases (gate_iff h hk i).mp gi with ui|ui <;>
    rcases (gate_iff h hk j).mp gj with uj|uj
  · exact False.elim (d (ui.trans uj.symm))
  · exact ⟨turn,i,j,Or.inl rfl,hi,hj,ui.symm ▸ p.1,uj.symm ▸ p.2⟩
  · exact ⟨turn.symm,i,j,Or.inr rfl,hi,hj,ui.symm ▸ p.2,uj.symm ▸ p.1⟩
  · exact False.elim (d (ui.trans uj.symm))

def Acquired (e : Mask n ≃ Mask n) (a : Mask n) (w : World (Fin n)) (i : Fin n) :=
  let r := see a w
  certain r i (read r i) ∧ openBit (see (e a) w) i ∧ recall r i = see (e a) w

omit [NeZero n] in
theorem already_known (e : Mask n ≃ Mask n) (a : Mask n) (w : World (Fin n)) (i : Fin n)
    (h : e a i = true) : ¬ Acquired e a w i := by
  intro g
  obtain ⟨v,hv,t⟩ := g.2.1 (!read (see (e a) w) i)
  exact (Bool.eq_not_self _).mp (((certain_when_lit _ _ h w) v hv).symm.trans t)

omit [NeZero n] in
theorem still (a : Mask n) (w : World (Fin n)) (i : Fin n) :
    ¬ Acquired (Equiv.refl _) a w i := by
  intro g
  obtain ⟨v,hv,t⟩ := g.2.1 (!read (see a w) i)
  exact (Bool.eq_not_self _).mp ((g.1 v hv).symm.trans t)

theorem ambiguity (h : 2 ≤ n) (a : Mask n) (ha : Good a) (inside : bad a 0 = false) :
    ∃ (e : Mask n ≃ Mask n) (i : Fin n), Direction e ∧
      Compatible plain h (along plain e) ∧ Compatible plain h (along plain e.symm) ∧
      Cover (e a) a ∧ Cover a (e.symm a) ∧
      ∀ w, Acquired e a w i ∧ ¬ Acquired e.symm a w i := by
  obtain ⟨e,i,j,he,hi,hj,le,ge⟩ := two_orders h a ha inside
  have H := (compatible plain h).2
  have both : Compatible plain h (along plain e) ∧ Compatible plain h (along plain e.symm) := by
    rcases he with rfl|rfl
    · exact H
    · exact H.symm
  have low : Good (link i a) := by rw [Good,preserves h]; exact ha
  refine ⟨e,i,he,both.1,both.2,?_,?_,fun w => ?_⟩
  · rw [le]
    exact (lower h ha low).mpr ⟨i,hi,rfl⟩
  · rw [ge]
    exact no_between hj
  · obtain ⟨g,b⟩ := (compare _ _).1.mp hi
    have dark : link i a i = false := by simp [link,g,b,StillGround.flip]
    constructor
    · refine ⟨certain_when_lit _ _ b w,?_,?_⟩
      · rw [le]
        exact open_when_dark dark _
      · rw [le]
        exact (step_back h hi w).1
    · apply already_known
      rw [ge]
      exact (recover_iff _ _).mp hj.1 i b

/-- A present-only randomized test may have the entire operator, the
wavefunction and the physical row, even the hidden bits. For the two
opposite completions its probabilities of a correct answer sum to one.
A rule-dependent experiment (for example a second time of access) would
have different inputs and is explicitly outside this quantifier. -/
theorem equal_odds (h : 2 ≤ n) (a : Mask n) (ha : Good a) (inside : bad a 0 = false)
    (u : Data n) (c : ℂ)
    (guess : Law (Point n) (Term n) → (Point n → ℂ) → Point n → Fin n → ℝ) :
    ∃ (e : Mask n ≃ Mask n) (i : Fin n), Direction e ∧
    Acquired e a (world u) i ∧ ¬ Acquired e.symm a (world u) i ∧
    let yes := fun d => guess (law plain h) (ray plain c ∘ along plain d) (a,u,plain a u) i
    (yes e + (1-yes e.symm))/2 = 1/2 := by
  obtain ⟨e,i,he,x,y,_,_,z⟩ := ambiguity h a ha inside
  refine ⟨e,i,he,(z _).1,(z _).2,?_⟩
  dsimp only
  rw [x.2 c,y.2 c]
  ring

end ClockNetwork.Resident.Ring
