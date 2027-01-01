import TorusQuadraticTestBase

/-! # The compressed matrix determines all mixed moments through degree four -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Quadrature
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
namespace Scale
open Signal.Gaussian (avg avg_eq)

def power (i : AllMode) (f : Labels → ℝ) (n k : ℕ) (z : Labels) : ℂ :=
  z i ^ n * (f z : ℂ) * conj (z i) ^ k

variable (i : AllMode) (f : Labels → ℝ) (hf : Measurable f)
  {C : ℝ} (hC : ∀ z, |f z| ≤ C)

include hf hC in
private theorem int (μ ν : AllOcc) :
    Integrable (fun z => coeff μ z * (f z : ℂ) * conj (coeff ν z)) (law AllMode) := by
  have h := weak_integrable f hf hC (basis AllMode μ) (basis AllMode ν)
  rw [analyze_basis,analyze_basis] at h
  refine h.congr ?_
  filter_upwards [mode_ae μ,mode_ae ν] with z hp hq
  rw [hp,hq,starRingEnd_self_apply]

include hf hC in
theorem power_avg (n k : ℕ) :
    avg (power i f n k) =
      (Real.sqrt (n.factorial : ℝ) : ℂ) * (Real.sqrt (k.factorial : ℝ) : ℂ) *
        matrix f (occ i n) (occ i k) := by
  have he : power i f n k =
      ((Real.sqrt (n.factorial : ℝ) : ℂ)*(Real.sqrt (k.factorial : ℝ) : ℂ)) •
      (fun z => coeff (occ i n) z * (f z : ℂ) * conj (coeff (occ i k) z)) := by
    funext z
    simp only [power,Pi.smul_apply,smul_eq_mul,coeff_occ,map_div₀,map_pow,Complex.conj_ofReal]
    have hp (l : ℕ) : (Real.sqrt (l.factorial : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (show 0 < (l.factorial : ℝ) by positivity)).ne'
    have hn := hp n
    have hk := hp k
    field_simp
  rw [he,map_smul,smul_eq_mul,avg_eq (int f hf hC _ _)]
  rfl

def ScalarBlock (i : AllMode) (f : Labels → ℝ) (r : ℂ) : Prop :=
  ∀ n k : ℕ, n ≤ 4 → k ≤ 4 →
    matrix f (occ i n) (occ i k) = if n = k then r else 0

include hf hC in
theorem power_scalar {r : ℂ} (hr : ScalarBlock i f r) {n k : ℕ} (hn : n ≤ 4) (hk : k ≤ 4) :
    avg (power i f n k) = if n = k then (n.factorial : ℂ) * r else 0 := by
  rw [power_avg i f hf hC,hr n k hn hk]
  split
  · rename_i h
    subst k
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast]
  rw [mul_zero]

#print axioms power_scalar
end Scale
end ADM.Quantum.AntiWick.Infinite.Quadrature
