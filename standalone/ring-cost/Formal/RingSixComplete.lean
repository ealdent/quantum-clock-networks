import Formal.RingSixCross
import Formal.RingTensor

/-!
Passing the four cells through a complete family of product rows.
The full answer may vanish on a row where the nominal product is
nonzero. Equality of *total squared norms* rules out exactly this loophole.
-/
noncomputable section
namespace RingSix


variable {L : Type*} [Fintype L]

theorem sq_eq {f g : L → ℂ} (h : ∀ l, ‖f l‖ = ‖g l‖) : RingTensor.sq f = RingTensor.sq g := by simp only [RingTensor.sq,h]

theorem sq_live {f g : L → ℂ} (same : RingTensor.sq f = RingTensor.sq g) (few : ∀ l, f l = 0 ∨ f l = g l) :
    ∀ l, f l = g l := by
  have d : ∑ l, (‖g l‖^2-‖f l‖^2) = 0 := by
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr same.symm
  have n (l) (_ : l ∈ Finset.univ) : 0 ≤ ‖g l‖^2 - ‖f l‖^2 := by
    rcases few l with k|k
    · rw [k,norm_zero,zero_pow (by decide),sub_zero]; exact sq_nonneg _
    · rw [k,sub_self]
  intro l
  rcases few l with k|k
  · have s := (Finset.sum_eq_zero_iff_of_nonneg n).mp d l (Finset.mem_univ _)
    simpa [k,eq_comm] using s
  exact k

def corners (i j : J) := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)

structure Resolved (A B C : Triple ℂ) (X : M ℂ)
    (P : L → M ℂ) (U V : L → Triple ℂ) : Prop where
  b : ∀ l j, bFits A C j (U l j)
  c : ∀ l k, cFits A B k (V l k)
  chosenB : bFits A C 2 (B 2)
  chosenC : cFits A B 2 (C 2)
  uniform : ∀ l j k, ‖tri (P l) (U l j) (V l k)‖ = ‖tri (P l) (U l 2) (V l 2)‖
  minor : ∀ l i j, corners i j →
    tri (P l) (U l j) (V l i) * tri (P l) (U l 2) (V l 2) =
    tri (P l) (U l j) (V l 2) * tri (P l) (U l 2) (V l i)
  mass : ∀ g b c : Form, ∃ u v : J → ℝ, ∀ j k,
    RingTensor.sq (fun l => g (P l)*b (U l j)*c (V l k)) = u j*v k ∧
      (g X*b (B j)*c (C k) ≠ 0 → u j*v k ≠ 0)

variable {A B C : Triple ℂ} {X : M ℂ} {P : L → M ℂ} {U V : L → Triple ℂ}

theorem Resolved.impossible (r : Resolved A B C X P U V) (n : tri X (B 2) (C 2) ≠ 0)
    {i j : J} {g b c d f : Form} (h : Cross A B C X i j g b c d f) : False := by
  let T (a k : J) (l : L) := tri (P l) (U l a) (V l k)
  let S (a k : J) (l : L) := g (P l)*b (U l a)*c (V l k)
  have ne : j ≠ i ∧ 2 ≠ i ∧ 2 ≠ j := by
    rcases h.order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have row (a) (ha : a ≠ i) : T a 2 = S a 2 := by
    funext l
    unfold T S
    rw [h.decomp _ _ _ _ ha ne.2.2 (r.b l a) (r.c l 2),h.missC _ (r.c l 2),mul_zero,add_zero]
  have col : T 2 i = S 2 i := by
    funext l
    unfold T S
    rw [h.decomp _ _ _ _ ne.2.1 ne.1.symm (r.b l 2) (r.c l i),h.missB _ (r.b l 2),mul_zero,zero_mul,add_zero]
  have same (a k) : RingTensor.sq (T a k) = RingTensor.sq (S 2 2) := by
    rw [← row _ ne.2.1]
    exact sq_eq (fun l => r.uniform l a k)
  obtain ⟨u,v,m⟩ := r.mass g b c
  have m' (a k) : RingTensor.sq (S a k) = u a*v k := (m a k).1
  have a := same j 2
  have k := same 2 i
  rw [row _ ne.1,m',m'] at a
  rw [col,m',m'] at k
  have e : u 2*v 2 ≠ 0 := by
    apply (m 2 2).2
    have y := r.chosenB
    have z := r.chosenC
    rw [h.decomp 2 2 _ _ ne.2.1 ne.2.2 y z,h.missB _ y,mul_zero,zero_mul,add_zero] at n
    exact n
  have a' := mul_right_cancel₀ (right_ne_zero_of_mul e) a
  have k' := mul_left_cancel₀ (left_ne_zero_of_mul e) k
  have agree : ∀ l, T j i l = S j i l := by
    apply sq_live
    · rw [same,m',m',a',k']
    intro l
    by_cases z : T 2 2 l = 0
    · left
      apply norm_eq_zero.mp
      rw [show ‖T j i l‖ = ‖T 2 2 l‖ from r.uniform l j i,z,norm_zero]
    right
    apply mul_right_cancel₀ z
    rw [show T j i l*T 2 2 l = T j 2 l*T 2 i l from r.minor l i j h.order,
      row _ ne.1,col,row _ ne.2.1]
    unfold S
    ring
  obtain ⟨u',v',w⟩ := r.mass g d f
  apply (w j i).2 h.live
  rw [← (w j i).1,RingTensor.sq]
  apply Finset.sum_eq_zero
  intro l _
  have p := agree l
  unfold T S at p
  rw [h.decomp _ _ _ _ ne.1 ne.1.symm (r.b l j) (r.c l i),add_eq_left] at p
  simp [p]

end RingSix
