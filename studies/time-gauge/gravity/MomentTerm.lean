import MomentShift

/-! # Direct complex-torus evaluation of a shifted generator -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Filter HJ
open scoped Topology Polynomial
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2130


/-- At a configuration with field range in a compact positive interval,
every family approximating the prescribed Euler moments gives this same
normalized complex integral. See `mean_apply` for the triple integral. -/
theorem term_limit {Y : L} (α : ℂ) (z : Q) {a b : ℝ} (ha : 0 < a)
    (hy : ∀ x, eval x (region.read z Y) ∈ Set.Icc a b)
    (k : ℕ) (f : ℂ[X]) (A : L) (w : Wave) (hf : ∀ j : ℕ, j < k → f.eval (j:ℂ) = 0)
    (F : ℕ → ℕ →₀ ℂ) (hF : Approximates α a b F) :
    Tendsto (fun n => (F n).sum (fun j c =>
      c * ((f.eval (j:ℂ) • mult (A * Y^(j-k)) w : Wave).val z))) atTop
      (𝓝 (f.eval α * mean (asComplex (region.read z A) *
        exponent (α-(k:ℂ)) (region.read z Y) (fun x => ha.trans_le (hy x).1)) * w.val z)) := by
  have e := (hF.integrated hy (fun x => ha.trans_le (hy x).1)
    (region.read z A) k f hf).mul_const (w.val z)
  refine e.congr' (Eventually.of_forall fun n => ?_)
  rw [Finsupp.sum_mul]
  apply Finsupp.sum_congr
  intro j _
  have v : region.calculus.value z (A * Y^(j-k)) =
      avg (region.read z A * (region.read z Y)^(j-k)) := by
    change avg (region.read z (A * Y^(j-k))) = _
    rw [map_mul,map_pow]
  rw [w_smul,mult_apply,v]
  ring

#print axioms term_limit
end ADM.Quantum.Response.Mellin
