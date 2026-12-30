import ShapePower

/-! # Independent control of the matter coefficient and the positive curvature ratio

No independent formal variable is needed for the integer insertions.
Both factors can be realized simultaneously by actual smooth configurations. -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

theorem insertion_profiles (F B : R) (hb : Half.Positive B) :
    ∃ z : Q, ShapeTime.Regular z ∧ (g z).v * phi z = F ∧
      region.read z invariantRatio = B ∧
      ∀ (N : R) (j : ℕ), (insertion N j).val z = (avg (N * (F * B^j)) : ℂ) := by
  have hn : (1:ℝ) ≠ 0 := one_ne_zero
  obtain ⟨y,_,hy,ht⟩ := ShapeTime.clock_onto hn 0 ((-1/4:ℝ) • ShapeTime.logField B)
  let z := fixed y ((g y).w * F)
  have hq : (g z).q = (g y).q := rfl
  have hz : ShapeTime.Regular z := by
    intro x
    rw [ShapeTime.fourth_metric hq]
    exact hy x
  have e : (g z).v * phi z = F := by
    rw [ShapeTime.g_ext hq,show phi z = (g y).w * F from rfl,
      ← mul_assoc,(g y).volume,one_mul]
  have h : region.read z invariantRatio = B := by
    rw [ratio_metric hq]
    apply eval_ext
    intro x
    rw [ratio_clock hn hy,ht,map_smul,smul_eq_mul,ShapeTime.log_eval hb]
    convert Real.exp_log (hb x) using 2
    ring
  refine ⟨z,hz,e,h,fun N j => ?_⟩
  rw [insertion_at,e,h]

theorem insertion_unit :
    ∃ z : Q, ShapeTime.Regular z ∧ ∀ (N : R) (j : ℕ), (insertion N j).val z = (avg N : ℂ) := by
  obtain ⟨z,hz,_,_,h⟩ := insertion_profiles 1 1 (fun x => by rw [map_one]; exact zero_lt_one)
  exact ⟨z,hz,fun N j => by rw [h,one_pow,one_mul,mul_one]⟩

theorem insertion_ne_zero (j : ℕ) : insertion 1 j ≠ 0 := by
  obtain ⟨z,_,h⟩ := insertion_unit
  intro e
  have w := h 1 j
  rw [e,avg_one,Complex.ofReal_one] at w
  exact zero_ne_one w

#print axioms insertion_profiles
#print axioms insertion_unit
#print axioms insertion_ne_zero

end ADM.Quantum.Response.Order
