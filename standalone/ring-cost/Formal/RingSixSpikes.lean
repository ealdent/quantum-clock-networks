import Formal.RingSixPin

/-!
A product background and two genuine corner changes become a
three-term diagonal tensor. Only one nonzero coordinate of each
background vector is needed, so a single surviving fiber is covered.
-/
noncomputable section
namespace RingSix

def exceptions (i j k : J) := i = j ∧ j = k ∧ k ≠ 2

structure Spikes (A B C : Triple ℂ) (x y z : J → ℂ) : Prop where
  third : x 2 ≠ 0
  next : y 2 ≠ 0
  last : z 2 ≠ 0
  back : ∀ i j k, ¬exceptions i j k → tri (A i) (B j) (C k) = x i*y j*z k
  changed : ∀ i, i ≠ 2 → tri (A i) (B i) (C i) ≠ x i*y i*z i

def clear (x : J → ℂ) (A : Triple ℂ) : Triple ℂ :=
  fun i => if i = 2 then A 2 else A i - (x i/x 2) • A 2

def lone (x : J → ℂ) (i : J) : ℂ := if i = 2 then x 2 else 0

namespace Spikes
variable {A B C : Triple ℂ} {x y z : J → ℂ} (p : Spikes A B C x y z)
include p

theorem rot : Spikes B C A y z x := by
  refine ⟨p.next,p.last,p.third,?_,?_⟩
  · intro i j k n
    rw [← cycle,p.back]
    · ring
    · rintro ⟨rfl,rfl,h⟩
      exact n ⟨rfl,rfl,h⟩
  intro i g
  rw [← cycle,mul_comm _ (x i),← mul_assoc]
  exact p.changed _ g

theorem step : Spikes B C (clear x A) y z (lone x) := by
  apply rot
  have f (j k : J) : tri (A 2) (B j) (C k) = x 2*y j*z k := by
    apply p.back
    rintro ⟨rfl,rfl,n⟩
    exact n rfl
  refine ⟨p.third,p.next,p.last,?_,?_⟩
  · intro i j k n
    by_cases d : i = 2
    · subst i; simpa [clear,lone] using f j k
    rw [clear,if_neg d,lone,if_neg d,tri_sub,tri_scale,p.back _ _ _ n,f]
    have h := p.third
    field_simp
    ring
  intro i g
  rw [clear,if_neg g,lone,if_neg g,tri_sub,tri_scale,f,zero_mul,zero_mul,sub_ne_zero]
  have e : x i/x 2 * (x 2*y i*z i) = x i*y i*z i := by
    have h := p.third
    field_simp
  rw [e]
  exact p.changed _ g

theorem impossible : False := by
  have q := p.step.step.step
  apply diagonal (A := clear x A) (B := clear y B) (C := clear z C)
  intro i
  constructor
  · by_cases n : i = 2
    · subst i
      rw [q.back _ _ _ (by simp [exceptions])]
      exact mul_ne_zero (mul_ne_zero q.third q.next) q.last
    simpa [lone,n] using q.changed i n
  intro j k h
  rw [q.back]
  · by_cases a : i = 2
    · subst i
      rcases h with b|b <;> simp [lone,b]
    simp [lone,a]
  rintro ⟨rfl,rfl,_⟩
  exact h.elim (fun z => z rfl) (fun z => z rfl)

end Spikes

/-- Besides the two corners, only the fiber with last two labels
    equal to 2 may have survived. -/
theorem no_fiber {A B C : Triple ℂ} (u : tri (A 0) (B 0) (C 0) ≠ 0)
    (v : tri (A 1) (B 1) (C 1) ≠ 0) (w : tri (A 2) (B 2) (C 2) ≠ 0)
    (h : ∀ i j k, ¬exceptions i j k → j ≠ 2 ∨ k ≠ 2 → tri (A i) (B j) (C k) = 0) : False := by
  let r : J → ℂ := fun j => if j = 2 then 1 else 0
  apply Spikes.impossible (A := A) (B := B) (C := C)
    (x := fun i => tri (A i) (B 2) (C 2)) (y := r) (z := r)
  refine ⟨w,one_ne_zero,one_ne_zero,?_,?_⟩
  · intro i j k n
    by_cases d : j ≠ 2 ∨ k ≠ 2
    · rw [h _ _ _ n d]
      rcases d with b|b <;> simp [r,b]
    push Not at d
    simp [r,d]
  intro i n
  simp only [r,if_neg n,mul_zero]
  rcases casesJ i with rfl|rfl|rfl
  · exact u
  · exact v
  · exact False.elim (n rfl)

end RingSix
