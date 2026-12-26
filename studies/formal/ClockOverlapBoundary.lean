import Formal.ClockOverlapBothBanks

/-! Hold even the new relation fixed. There are possible current
readings at which acquisition of a specific answer by the *joint*
resident is different for the two symmetries. Both respect every
coupling, all ground amplitudes, and the measured comparison. -/
noncomputable section
namespace ClockNetwork.Overlap.Pair
open Resident Wire
variable {n : ℕ} {i j k : Fin n}

def witness (x : Word n) (i : Fin n) : Row n := (x,compareCell (i,none) x)

theorem read_masks (h : 2 ≤ n) (ne : i ≠ j) {x : Word n}
    (a : x.flags i = true) (b : x.flags j = true) :
    let r := witness x i
    combined r = x.flags ∧
    combined (optional i j i r) = StillGround.flip i x.flags ∧
    combined (optional i j j r) = x.flags := by
  have t : penalty i j (witness x i) = 0 :=
    (local_constraint h ne _ _).mpr (Or.inl rfl)
  have p := enabled h ne _ t
  dsimp only
  rw [optional,optional,if_pos p,if_pos p]
  refine ⟨?_,?_,?_⟩ <;> funext d
  all_goals
    by_cases u : d = i
    · subst d
      simp [combined,witness,coupled,cross,relabel,flag_comparison,StillGround.flip,ne,a]
    by_cases v : d = j
    · subst d
      simp [combined,witness,coupled,cross,relabel,flag_comparison,StillGround.flip,Ne.symm ne,b]
    simp [combined,witness,coupled,cross,relabel,flag_comparison,StillGround.flip,u,v]

theorem boundary (h : 2 ≤ n) (ne : i ≠ j) {x : Word n}
    (a : x.flags i = true) (b : x.flags j = true) (c : x.flags k = false) :
    let r := witness x i
    penalty i j r = 0 ∧ agree i j r.1 r.2 = false ∧
    fixed i j (optional i j i) ∧ fixed i j (optional i j j) ∧
    LearnedBoth (optional i j i r) r x.data i ∧
    ¬ LearnedBoth (optional i j j r) r x.data i ∧ ¬ LearnedBoth r r x.data i := by
  have d : k ≠ i := by rintro rfl; simp [a] at c
  obtain ⟨u,v,w⟩ := read_masks h ne a b
  refine ⟨(local_constraint h ne _ _).mpr (Or.inl rfl),
    by simp [witness,agree,flag_comparison,StillGround.flip,a,b],
    preserved h ne (Or.inl rfl),preserved h ne (Or.inr rfl),?_,?_,still _ _ _⟩
  · rw [joint_iff,u,v]
    have t := (information (StillGround.flip i x.flags) i
      (by simp [StillGround.flip,a]) x.data).mpr ⟨k,d,by simp [StillGround.flip,d,c]⟩
    rw [StillGround.flip_flip] at t
    exact t
  · rw [joint_iff,u,w]
    exact fun t => t.2.1 t.2.2

/-- Fix one populated ground state, the actual entire two-bank
configuration and any present-only measurement. Even arbitrary
coherent access to that wave gives identical input in the two cases. -/
theorem no_test {X : Type} (h : 2 ≤ n) (ne : i ≠ j) {x : Word n}
    (a : x.flags i = true) (b : x.flags j = true) (c : x.flags k = false)
    (f : Double (Word n)) (t : (coupled i j).Fit f)
    (test : Law (Row n) (Knob n) → Double (Word n) → Row n → X) :
    let r := witness x i
    LearnedBoth (optional i j i r) r x.data i ∧
      ¬ LearnedBoth (optional i j j r) r x.data i ∧
      test (coupled i j) (f ∘ optional i j i) r =
      test (coupled i j) (f ∘ optional i j j) r := by
  obtain ⟨_,_,p,q,l,u,_⟩ := boundary h ne a b c
  exact ⟨l,u,by rw [p.2.1 f t,q.2.1 f t]⟩

theorem supported (h : 2 ≤ n) (ne : i ≠ j) (x : Word n) :
    ∃ f, (coupled i j).Fit f ∧ f (witness x i) = 1 := by
  let g : Word n → ℂ := fun _ => 1
  have m : (device n).Fit g := (populated x).1
  refine ⟨_,(Law.energy_zero _ _).mp ((paired h ne _).mpr ⟨g,g,m,m,rfl⟩),?_⟩
  have t := (derived h ne x (compareCell (i,none) x)).mp
    ((local_constraint h ne _ _).mpr (Or.inl rfl))
  rw [Pi.add_apply,Function.comp_apply]
  change graph g _ (x,compareCell (i,none) x) + graph g _ (compareCell (i,none) x,x) = 1
  rw [swapped m _ x]
  rcases t with l|l
  · rw [← l]; simp [graph,Ne.symm (separate ne x),g]
  · rw [← l]; simp [graph,separate ne x,g]

end ClockNetwork.Overlap.Pair
