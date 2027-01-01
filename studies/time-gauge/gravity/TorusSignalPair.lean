import TorusSignalGauss

/-! # Charged Gaussian moments with the neutral pair counterterm -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

open LatticeCharge (Site)
namespace Gaussian
variable (j : Site)

abbrev pos : AllMode := .inr (j,true)
abbrev neg : AllMode := .inr (j,false)

theorem distinct : pos j ≠ neg j := by simp [pos,neg]

theorem kernel_complex (z : Labels) : (kernel j z : ℂ) =
    plus j z * minus j z * conj (plus j z) * conj (minus j z) - 1 -
      plus j z * minus j z - conj (plus j z) * conj (minus j z) := by
  rw [kernel,Complex.ofReal_sub,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_one,Complex.ofReal_ofNat,Complex.re_eq_add_conj,map_mul,
    ← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    ← Complex.mul_conj]
  ring

def weighted : (Labels → ℂ) →ₗ[ℂ] ℂ :=
  avg.comp (LinearMap.mul ℂ (Labels → ℂ) (fun z => (kernel j z : ℂ)))

theorem weighted_eq {f : Labels → ℝ} (hf : Integrable (fun z => kernel j z * f z) (law AllMode)) :
    weighted j (fun z => (f z : ℂ)) = Complex.ofReal (∫ z, kernel j z * f z ∂law AllMode) := by
  rw [← avg_real hf]
  simp only [Complex.ofReal_mul]
  rfl

theorem weighted_mon (p q r s : ℕ) :
    weighted j (mon (pos j) (neg j) p q r s) =
      val (p+1) (q+1) (r+1) (s+1) - val p q r s -
        val (p+1) (q+1) r s - val p q (r+1) (s+1) := by
  let M := mon (pos j) (neg j)
  have e : (fun z => (kernel j z : ℂ)) * M p q r s =
      M (p+1) (q+1) (r+1) (s+1) - M p q r s -
      M (p+1) (q+1) r s - M p q (r+1) (s+1) := by
    funext z
    simp only [Pi.mul_apply,kernel_complex,Pi.sub_apply,M,mon,pow_succ]
    unfold plus minus pos neg
    ring
  change avg ((fun z => (kernel j z : ℂ)) * M p q r s) = _
  rw [e,map_sub,map_sub,map_sub]
  simp only [M,mon_rule (distinct j)]

theorem centered : (∫ z, kernel j z ∂law AllMode) = 0 := by
  have he := weighted_mon j 0 0 0 0
  have ha : weighted j (mon (pos j) (neg j) 0 0 0 0) =
      Complex.ofReal (∫ z, kernel j z ∂law AllMode) := by
    unfold mon
    simpa only [pow_zero,mul_one,Complex.ofReal_one] using
      weighted_eq j (f:=fun _ => 1) (by simpa only [mul_one] using (kernel_good j).int)
  rw [ha] at he
  norm_num [val] at he
  exact he

#print axioms weighted_mon
#print axioms centered
end Gaussian
end ADM.Quantum.AntiWick.Infinite.Signal
