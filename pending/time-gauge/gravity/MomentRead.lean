import MomentReadLinear

/-! # Complex-power evaluation of the actual scalar insertion -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Filter HJ
open scoped Topology Polynomial
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2130

open Wheeler

variable {z : Q}

theorem readPower_term (α : ℂ) (hz : ShapeTime.Regular z)
    (k : ℕ) (f : ℂ[X]) (A : L) (w : Wave) (hf : ∀ j : ℕ, j < k → f.eval (j:ℂ) = 0) :
    readPower α z (fun j : ℕ => f.eval (j:ℂ) • mult (A * Order.invariantRatio^(j-k)) w) =
      f.eval α * mean (asComplex (region.read z A) *
        exponent (α-(k:ℂ)) (region.read z Order.invariantRatio) (ratio_pos hz)) * w.val z := by
  obtain ⟨a,b,ha,hy⟩ := ratio_bounds hz
  apply tendsto_nhds_unique (readPower_limit α hz (Order.tower_term _ k f A w hf))
  exact term_limit α z ha hy k f A w hf _ (uniform α ha)

theorem readPower_smeared (α : ℂ) (hz : ShapeTime.Regular z) (N : R) :
    readPower α z (Order.insertion N) =
      mean (asComplex (N * ((g z).v * phi z)) *
        exponent α (region.read z Order.invariantRatio) (ratio_pos hz)) := by
  have h := readPower_term α hz 0 1 (region.constant N * (metric.v * scalar)) seed
    (fun j hj => (Nat.not_lt_zero j hj).elim)
  rw [map_mul (region.read z),Region.read_const,map_mul (region.read z),read_v,read_scalar,
    Nat.cast_zero,sub_zero,Polynomial.eval_one,one_mul,seed_apply,mul_one] at h
  change readPower α z (fun j => Order.insertion N j) = _
  simpa only [Order.insertion,Polynomial.eval_one,one_smul,mult_seed,Nat.sub_zero,mul_assoc]
    using h

/-- The unit smearing is exactly the excited conditional reading. Both
sides were extended by zero off the chart. -/
theorem readPower_insertion (m r : ℝ) (z : Q) :
    readPower (alpha m r) z (Order.insertion 1) = value m r z := by
  by_cases hz : ShapeTime.Regular z
  · rw [readPower_smeared _ hz,one_mul,value_eq m r hz]
  · rw [readPower_irregular _ hz,value,dif_neg hz]

#print axioms readPower_term
#print axioms readPower_smeared
#print axioms readPower_insertion
end ADM.Quantum.Response.Mellin
