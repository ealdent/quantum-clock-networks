import ClockFlow.PhaseCube

/-! Exponentially many centers are needed to cover a product phase
orbit when each normalized overlap has small one-bit differences. -/
noncomputable section
namespace ClockFlow.Cube
open Finset Real
variable {D S : Type*} [DecidableEq D] [Fintype D] [Fintype S]
    {f : Bits D → ℝ} {c : ℝ}

theorem pair_mgf (t a b : ℝ) (h : |a-b| ≤ c) :
    (exp (t*a)+exp (t*b))/2 ≤ exp (t^2*c^2/8)*exp (t*((a+b)/2)) := by
  have d : (t*((a-b)/2))^2/2 ≤ t^2*c^2/8 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hh
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg t)]
  have z := mul_le_mul_of_nonneg_right
    ((binary_mgf _).trans (exp_le_exp.mpr d)) (exp_pos (t*((a+b)/2))).le
  rw [cosh_eq,div_mul_eq_mul_div,add_mul,← exp_add,← exp_add,
    show t*((a-b)/2)+t*((a+b)/2)=t*a by ring,
    show -(t*((a-b)/2))+t*((a+b)/2)=t*b by ring] at z
  exact z

theorem flip_sum (i : D) (g : Bits D → ℝ) :
    ∑ x, g (flip i x) = ∑ x, g x :=
  Equiv.sum_comp (Equiv.ofBijective (flip i) (Function.Involutive.bijective (flip_flip i))) g

theorem one_bit (h : Small f c) (i : D) (t : ℝ) :
    (∑ x, exp (t*f x)) ≤ exp (t^2*c^2/8)*∑ x, exp (t*mix i f x) := by
  have w := sum_le_sum (s := univ)
    fun x _ => pair_mgf t _ _ (h i x)
  rw [← sum_div, sum_add_distrib, flip_sum i (fun y => exp (t*f y)),
    ← mul_sum, add_self_div_two] at w
  exact w

theorem many_bits (h : Small f c) (l : List D) (t : ℝ) :
    (∑ x, exp (t*f x)) ≤ exp (l.length * (t^2*c^2/8))*∑ x, exp (t*smooth l f x) := by
  induction l generalizing f with
  | nil => simp [smooth]
  | cons i l ih =>
    refine (one_bit h i t).trans ?_
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm,exp_add,mul_assoc,smooth]
    exact mul_le_mul_of_nonneg_left (ih (mix_small h i)) (exp_pos _).le

theorem cover (F : S → Bits D → ℝ) (l : List D) {t b r : ℝ} (pos : 0 ≤ t)
    (small : ∀ s, Small (F s) c) (mean : ∀ s x, smooth l (F s) x ≤ b)
    (hit : ∀ x, ∃ s, r ≤ F s x) :
    exp (t*(r-b) - l.length * (t^2*c^2/8)) ≤ Fintype.card S := by
  let M := (Fintype.card (Bits D):ℝ)
  have m : 0 < M := by unfold M; exact_mod_cast Fintype.card_pos
  have u : M * exp (t*r) ≤
      Fintype.card S * (exp (l.length * (t^2*c^2/8)) * (M * exp (t*b))) := by
    calc
      _ = ∑ _x : Bits D, exp (t*r) := by simp [M]
      _ ≤ ∑ x, ∑ s, exp (t*F s x) := by
        refine sum_le_sum fun x _ => ?_
        obtain ⟨s,g⟩ := hit x
        refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left g pos)).trans ?_
        exact single_le_sum (f := fun j => exp (t*F j x)) (fun _ _ => (exp_pos _).le)
          (mem_univ s)
      _ = ∑ s, ∑ x, exp (t*F s x) := sum_comm
      _ ≤ ∑ _s : S, exp (l.length * (t^2*c^2/8)) * (M * exp (t*b)) := by
        refine sum_le_sum fun s _ => (many_bits (small s) l t).trans ?_
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        have a := sum_le_sum (s := univ) fun x _ =>
          exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mean s x) pos)
        simpa [M] using a
      _ = _ := by simp
  rw [mul_sub,sub_sub,exp_sub,exp_add,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ m
  linarith only [u]

theorem factor_cover (F : S → Bits D → ℝ) (l : List D) {N e : ℝ}
    (n : 0 < N) (length : (l.length:ℝ) = 2*N) (e₀ : e ≤ 1/4)
    (small : ∀ s, Small (F s) (8/N))
    (mean : ∀ s x, smooth l (F s) x ≤ 3/4)
    (hit : ∀ x, ∃ s, 1-e ≤ F s x) :
    exp (N*(1/4-e)^2/64) ≤ Fintype.card S := by
  have h := cover F l (t := N*(1/4-e)/32)
    (by have := sub_nonneg.mpr e₀; positivity) small mean hit
  rw [length] at h
  convert h using 2
  field_simp
  ring

end ClockFlow.Cube
