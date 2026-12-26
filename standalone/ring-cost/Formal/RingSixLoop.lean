import Formal.RingSixActive

/-!
If a satellite is active, a constant slice at the opposite site has
rank three. A singular two-by-two contraction has rank at most two.
An invertible one would give rank four. With all three satellites
inactive the two exceptional entries give the forbidden diagonal.
-/
noncomputable section
namespace RingSix

def labels : J → H := ![hh 0,hh 1,mid]
theorem labels_end {j : J} {i : D} (e : labels j = hh i) :
    j = 0 ∧ i = 0 ∨ j = 1 ∧ i = 1 := by
  rcases casesJ j with rfl|rfl|rfl <;> rcases casesD i with rfl|rfl <;>
    first | decide | exact False.elim ((by decide : ¬_) e)

variable {A B C : Quad ℂ} {P Q R : M ℂ}

theorem active_scale (p : Full P) (d : det P = 0) (i j : D) :
    P i j = P i 0 * (P 0 j/P 0 0) := by
  rw [← mul_div_assoc,eq_div_iff (p 0 0),separated d]

namespace Active
variable (f : Active A B C P Q R)
include f

theorem sing (q : det Q ≠ 0) : det (A (hh 0)) = 0 := by
  have b := f.rot.independent (.inl q)
  have c := f.rot.rot.independent (.inr q)
  let t := P 0 1 / P 0 0
  have e : mm (A (hh 0)) (B (1,1) - t • B (0,1)) = 0 := by
    apply four_tests c
    intro k
    rw [mm_sub_right,mm_scale_right,pair_sub,pair_scale]
    change tri (A (hh 0)) (B (1,1)) (C k) - t*tri (A (hh 0)) (B (0,1)) (C k) = 0
    have no (i : D) : ¬ equalEnds (hh 0) (i,1) k := by
      rintro ⟨l,h,s,_⟩
      exact (show (1:D) ≠ 0 by decide) (congrArg Prod.snd (s.trans h.symm))
    rw [f.back _ _ _ (no 1),f.back _ _ _ (no 0)]
    have p := f.p 0 0
    simp only [sides,hh,t]
    field_simp
    ring
  by_contra n
  have h := left_injective n
  apply indep_diff b (i := (0,1)) (j := (1,1)) (by decide) t
  apply h
  rw [mm_sub_right,sub_eq_zero] at e
  exact e.symm

theorem inactive : det Q = 0 := by
  by_contra n
  have z : A (hh 0) ≠ 0 := by
    intro x
    have m := f.back (hh 0) (hh 0) (hh 1) (by unfold equalEnds; decide)
    rw [x,tri_pair,pair_eq] at m
    exact mul_ne_zero (mul_ne_zero (f.p 0 0) (f.q 0 1)) (f.r 1 0)
      (by simpa [sides,hh] using m.symm)
  obtain ⟨u,v,h⟩ := rank_one (f.sing n) z
  have m := minor_dot (act (trn (B (0,0))) v) (act (trn (B (1,0))) v) (act (trn (B (0,1))) v)
    (act (C (0,0)) u) (act (C (0,1)) u) (act (C (1,0)) u)
  simp only [← tri_rank,← h] at m
  have l (b c : H) (w : b ≠ (0,0) ∨ c ≠ (0,0)) :
      tri (A (hh 0)) (B b) (C c) = sides P Q R (hh 0) b c := by
    apply f.back
    rintro ⟨i,g,rfl,rfl⟩
    exact w.elim (fun p => p g.symm) (fun p => p g.symm)
  rw [l (0,0) (0,1) (by decide),l (0,0) (1,0) (by decide),
    l (1,0) (0,0) (by decide),l (1,0) (0,1) (by decide),l (1,0) (1,0) (by decide),
    l (0,1) (0,0) (by decide),l (0,1) (0,1) (by decide),l (0,1) (1,0) (by decide)] at m
  apply mul_ne_zero (sub_ne_zero.mpr (f.changed 0))
    (mul_ne_zero (mul_ne_zero (f.p 0 1) (f.p 0 0))
      (mul_ne_zero (mul_ne_zero (f.r 1 0) (f.r 0 0)) n))
  simp only [det3,sides,hh,det,wedge] at m ⊢
  linear_combination m

theorem impossible : False := by
  let x (P R : M ℂ) (j : J) := P (labels j).2 0 * (R 0 (labels j).1/R 0 0)
  have n (L M : M ℂ) (p : Full L) (q : Full M) (i) : x L M i ≠ 0 :=
    mul_ne_zero (p _ _) (div_ne_zero (q _ _) (q _ _))
  have eq (i j k : J) :
      sides P Q R (labels i) (labels j) (labels k) = x P R i * x Q P j * x R Q k := by
    unfold sides
    rw [active_scale f.p f.rot.rot.inactive,active_scale f.q f.inactive,active_scale f.r f.rot.inactive]
    unfold x
    ring
  apply Spikes.impossible (A := A ∘ labels) (B := B ∘ labels) (C := C ∘ labels)
    (x := x P R) (y := x Q P) (z := x R Q)
  refine ⟨n _ _ f.p f.r _,n _ _ f.q f.p _,n _ _ f.r f.q _,?_,?_⟩
  · intro i j k g
    rw [← eq]
    apply f.back
    rintro ⟨u,a,b,c⟩
    have a' := labels_end a
    have b' := labels_end b
    have c' := labels_end c
    apply g
    rcases casesD u with rfl|rfl <;> simp at a' b' c' <;> rw [a',b',c'] <;> unfold exceptions <;> decide
  intro i ne
  rw [← eq]
  rcases casesJ i with rfl|rfl|rfl
  · exact f.changed 0
  · exact f.changed 1
  · exact False.elim (ne rfl)

end Active
end RingSix
