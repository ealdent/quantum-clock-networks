import ClockFlow.Angles

/-! A short polynomial on an interval and all the places where it
attains its bound. The ground point lies outside the interval. -/
noncomputable section
namespace ClockFlow.Distance
open Real Finset
variable {m : ℕ} {x q : ℝ}

def wave : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | m+2, x => 2*x*wave (m+1) x - wave m x

theorem on_circle (x : ℝ) (m : ℕ) : wave m (cos x) = cos (m*x) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [wave]
  | one => simp [wave]
  | more m h k =>
    rw [wave,h,k]
    have v : (↑(m+2 : ℕ):ℝ)*x = (↑(m+1 : ℕ):ℝ)*x+x := by push_cast; ring
    have w : (m:ℝ)*x = (↑(m+1 : ℕ):ℝ)*x-x := by push_cast; ring
    rw [v,w,cos_sub,cos_add]
    ring

theorem exterior (h : 0 < q) (m : ℕ) :
    wave m ((q+q⁻¹)/2) = (q^m+(q^m)⁻¹)/2 := by
  induction m using Nat.twoStepInduction with
  | zero => simp [wave]
  | one => simp [wave]
  | more m a b =>
    rw [wave,a,b,pow_succ,pow_succ]
    field_simp
    ring

theorem bounded (h : |x| ≤ 1) (m : ℕ) : |wave m x| ≤ 1 := by
  rw [← cos_arccos (abs_le.mp h).1 (abs_le.mp h).2,on_circle]
  exact abs_cos_le_one _

def nodes (m : ℕ) := (range (m+1)).image fun j : ℕ => cos ((j:ℝ)*π/m)
theorem count (m : ℕ) : (nodes m).card ≤ m+1 := card_image_le.trans_eq (card_range _)

theorem node_le {y : ℝ} (h : y ∈ nodes m) : y ≤ 1 := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp h
  exact cos_le_one _

theorem peak (hm : 0 < m) (h : |x| ≤ 1) :
    wave m x ^ 2 = 1 ↔ x ∈ nodes m := by
  have p : (0:ℝ) < m := by exact_mod_cast hm
  constructor
  · intro eq
    have a := cos_arccos (abs_le.mp h).1 (abs_le.mp h).2
    rw [← a,on_circle] at eq
    have e : sin (m*arccos x) = 0 := by nlinarith [sin_sq_add_cos_sq (m*arccos x)]
    obtain ⟨k,t⟩ := sin_eq_zero_iff.mp e
    have q : 0 ≤ (k:ℝ) := nonneg_of_mul_nonneg_left
      (t.symm ▸ mul_nonneg p.le (arccos_nonneg x) : 0 ≤ (k:ℝ)*π) pi_pos
    have b : (k:ℝ) ≤ m := le_of_mul_le_mul_right (by
      rw [t]; exact mul_le_mul_of_nonneg_left (arccos_le_pi x) p.le) pi_pos
    have q' : 0 ≤ k := by exact_mod_cast q
    have b' : k ≤ m := by exact_mod_cast b
    apply mem_image.mpr
    refine ⟨k.toNat,mem_range.mpr (by omega),?_⟩
    rw [show (k.toNat:ℝ) = k by exact_mod_cast (Int.toNat_of_nonneg q'),
      t,mul_div_cancel_left₀ _ p.ne',a]
  intro eq
  obtain ⟨j,_,rfl⟩ := mem_image.mp eq
  rw [on_circle,mul_div_cancel₀ _ p.ne']
  nlinarith [sin_sq_add_cos_sq (j*π),sin_nat_mul_pi j]

end ClockFlow.Distance
