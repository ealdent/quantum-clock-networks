import TorusQuadraticMomentPrice

/-! # Uniform removal of the boundary errors in the Heisenberg equations -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Real (exp)
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c r t : ℝ} {A : Finset Site}
  {x y : Space} {n N d : ℕ} {μ : AllOcc}

theorem defect_vanish (s c : ℝ) (A : Finset Site) (a : ℝ)
    {m : ℕ} (hx : ParticleCap x n) (hy : ParticleCap y m)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ i ∈ A, ∀ (b : Bool) (r t : ℝ), |r| ≤ a → |t| ≤ a →
      ‖⟪(corePath s c A N).evolve 1 r t x,
        defect s c A i b N t ((corePath s c A N).evolve 1 r t y)⟫_ℂ‖ < ε := by
  obtain ⟨C,hC,hg⟩ := W_growth s c A a
  obtain ⟨D,hD,hd⟩ := defect_weight s c A a
  let X := C * (((n:ℝ)+1) * ‖x‖)
  let Y := C * (((m:ℝ)+1) * ‖y‖)
  have hX : 0 ≤ X := by unfold X; positivity
  have hlim : Tendsto (fun N : ℕ => Real.sqrt ((N:ℝ)+1)) atTop atTop :=
    tendsto_atTop.2 fun b => by
      obtain ⟨k,hk⟩ := exists_nat_gt (b^2)
      filter_upwards [eventually_ge_atTop k] with N hN
      refine (le_abs_self b).trans ?_
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hk.le.trans
        ((Nat.cast_le.mpr hN).trans (le_add_of_nonneg_right zero_le_one)))
  filter_upwards [eventually_ge_atTop 8,hlim.eventually
    (eventually_gt_atTop (D*X*Y/ε))] with N hn hl i hi b r t hr ht
  have zx := (hg N r t hr ht x).trans (mul_le_mul_of_nonneg_left (W_cap N hx) hC.le)
  have zy := (hg N r t hr ht y).trans (mul_le_mul_of_nonneg_left (W_cap N hy) hC.le)
  apply (mul_lt_mul_iff_left₀ (show 0 < Real.sqrt ((N:ℝ)+1) by positivity)).mp
  refine (hd N hn i hi b t ht _ _).trans_lt ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left zx hD.le) zy
    (norm_nonneg _) (mul_nonneg hD.le hX)).trans_lt ((div_lt_iff₀' he).mp hl)

#print axioms W_time
#print axioms W_growth
#print axioms W_boundary_evolve
#print axioms defect_vanish
end ADM.Quantum.Osgood.Quadratic
