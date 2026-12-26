import Formal.ClockInterveneBorn

/-! A reversible shared contact. The complex Householder reflection fixes
the orthogonal complement of its normal, including private spectator modes. -/
noncomputable section
namespace ClockNetwork.Intervene
open scoped ComplexConjugate
open Complex Finset

variable {D : Type*} [Fintype D]
variable (x y z : Ket D)

theorem ip_swap : conj (ip x y) = ip y x := by
  simp [ip, innerPart, map_sum, mul_comm]

theorem ip_sub : ip x (y-z) = ip x y - ip x z := by
  simp only [ip, innerPart, Pi.sub_apply, mul_sub, sum_sub_distrib]
  ring

theorem sub_ip : ip (x-y) z = ip x z - ip y z := by
  rw [← ip_swap, ip_sub, map_sub, ip_swap, ip_swap]

theorem ip_scale (a : ℂ) : ip x (a • y) = a * ip x y := by
  simp only [ip, innerPart, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← mul_sum]
  ring

theorem scale_ip (a : ℂ) : ip (a • x) y = conj a * ip x y := by
  rw [← ip_swap, ip_scale, map_mul, ip_swap]

theorem ip_zero (h : ip x x = 0) : x = 0 := by
  rw [ip, self_part, self_part, ← Complex.ofReal_add, Complex.ofReal_eq_zero] at h
  have z (a : D → ℂ) (h₀ : mass a = 0) : a = 0 := by
    funext i
    have b := single_le_sum (f := fun k => normSq (a k))
      (fun k _ => normSq_nonneg _) (mem_univ i)
    exact Complex.normSq_eq_zero.mp (le_antisymm (b.trans_eq h₀) (normSq_nonneg _))
  funext b
  cases b
  · exact z _ (by linarith [mass_pos (x false), mass_pos (x true)])
  · exact z _ (by linarith [mass_pos (x false), mass_pos (x true)])

def reflect (d v : Ket D) := v - (2 / ip d d * ip d v) • d

theorem reflect_iso : ip (reflect z x) (reflect z y) = ip x y := by
  by_cases h : ip z z = 0
  · rw [ip_zero z h]
    simp [reflect]
  unfold reflect
  rw [sub_ip, ip_sub, ip_scale, scale_ip, ip_sub, ip_scale, map_mul,
    map_div₀, map_ofNat, ip_swap, ip_swap]
  field_simp
  ring

def mirror (d : Ket D) : Contact D D where
  run := reflect d
  iso := fun a b => reflect_iso a b d
  neg := by
    intro v
    have neg : ip d (-v) = -ip d v := by simp [ip, innerPart, sum_neg_distrib, add_comm]
    simp [reflect, neg, sub_eq_add_neg, add_comm]

theorem mirror_fixes (h : ip z x = 0) : (mirror z).run x = x := by
  simp [mirror, reflect, h]

theorem mirror_sends (hx : Normal x) (hy : Normal y) (real : ip x y = ip y x) :
    (mirror (x-y)).run x = y := by
  by_cases h : ip (x-y) (x-y) = 0
  · have f := ip_zero _ h
    rw [f]
    simpa [mirror, reflect] using sub_eq_zero.mp f
  have e : ip (x-y) (x-y) = 2 * ip (x-y) x := by
    rw [ip_sub, sub_ip, sub_ip, (normal_iff _).mp hx, (normal_iff _).mp hy, real]
    ring
  have k : 2 / ip (x-y) (x-y) * ip (x-y) x = 1 := by
    rw [div_mul_eq_mul_div, div_eq_iff h, one_mul, ← e]
  change reflect _ _ = _
  simp [reflect, k]

theorem mirror_twice : (mirror z).run ((mirror z).run x) = x := by
  by_cases h : ip z z = 0
  · rw [ip_zero z h]
    simp [mirror, reflect]
  have e : ip z (reflect z x) = -(ip z x) := by
    rw [reflect, ip_sub, ip_scale]
    field_simp
    ring
  change reflect z (reflect z x) = x
  rw [show reflect z (reflect z x) = reflect z x -
      (2 / ip z z * ip z (reflect z x)) • z from rfl, e, mul_neg, neg_smul]
  simp [reflect]

end ClockNetwork.Intervene
