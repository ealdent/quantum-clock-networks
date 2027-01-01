import SplitFlatCancelPotential

/-! # Vanishing of the constant and linear orders of both uniform ADM densities -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM Repeat
variable {n : ℕ}

private theorem flat_p (x : Cell n) (i j : I) : read (diagStep n) x (p i j) = 0 := by
  simp [read_p,momentumAt,diagStep]

private theorem flat_lower (x : Cell n) (i j : I) : read (diagStep n) x (loweredE i j) = 0 := by
  simp only [loweredE,read_total,read_mul,flat_p,mul_zero,sum_const_zero]

private theorem kinetic_value (x : Cell n) : read (diagStep n) x kinetic = 0 := by
  simp only [kinetic,pairE,read_mul,read_minus,read_total,flat_p,zero_mul,mul_zero,
    sum_const_zero,sub_zero]

theorem kinetic_site_zero (n : ℕ) (x : Cell n) : (expand n kinetic x).eval (diagStep n) = 0 := by
  rw [eval_expand]
  exact kinetic_value x

/-- The kinetic term has two momentum factors, so its first variation is zero at each site. -/
theorem kinetic_site_linear (v : Raw n) (x : Cell n) :
    (traced v (expand n kinetic x)).eval (diagStep n) = 0 := by
  change firstVariation v x kinetic = 0
  simp only [kinetic,pairE,first_mul,first_sub,first_total,read_mul,read_minus,read_total,
    flat_p,flat_lower,zero_mul,mul_zero,zero_add,add_zero,sum_const_zero,sub_zero]

theorem kinetic_zero (n : ℕ) : ∑ x : Cell n, (expand n kinetic x).eval (diagStep n) = 0 :=
  sum_eq_zero fun x _ => kinetic_site_zero n x

theorem kinetic_linear (v : Raw n) :
    ∑ x : Cell n, (traced v (expand n kinetic x)).eval (diagStep n) = 0 :=
  sum_eq_zero fun x _ => kinetic_site_linear v x

theorem kinetic_cancels (n : ℕ) : Cancels n kinetic :=
  ⟨kinetic_value, kinetic_linear⟩

theorem normal_cancels (n : ℕ) : Cancels n (normal 1) :=
  ((kinetic_cancels n).add (potential_cancels n)).mul_left
    (fun _ => by rw [read_coeff,read_coeff,map_one,map_one])

theorem flat_linear (v : Raw n) :
    (traced v (grid n (normal 1))).eval (diagStep n) = 0 :=
  (normal_cancels n).grid_linear v

#print axioms kinetic_site_zero
#print axioms kinetic_site_linear
#print axioms kinetic_zero
#print axioms kinetic_linear
#print axioms kinetic_cancels
#print axioms normal_cancels
#print axioms flat_linear

end ADM.Split.FlatPair
