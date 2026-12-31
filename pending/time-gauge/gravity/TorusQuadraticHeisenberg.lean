import TorusQuadraticHeisenbergCap

/-! # Uniform weak Heisenberg evolution of the two traveling ladders -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (Fock basis basis_left basis_right)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap raised)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c t a k ε : ℝ} {x y : Space} {n m N : ℕ} {A : Finset Site} {i : Site}
open Pair (waveDen waveNum gain)

/-- The annihilation matrix element converges on the whole closed time window
to the Bogoliubov prediction with the fixed initial ladder cutoff m. -/
theorem heisenberg (s : ℝ) (hc : c ≠ 0) (a : ℝ) (hi : i ∈ A) (b : Bool)
    (hx : ParticleCap x n) (hy : ParticleCap y m) :
    TendstoUniformlyOn
      (fun N t => ⟪(corePath s c A N).evolve 1 0 t x,
        annihilation (.inr (i,b)) N ((corePath s c A N).evolve 1 0 t y)⟫_ℂ)
      (fun t => conj (waveDen (gain s c i) t)/2 * ⟪x,annihilation (.inr (i,b)) m y⟫_ℂ +
        waveNum (gain s c i) t/2 * ⟪x,creation (.inr (i,!b)) m 0 y⟫_ℂ)
      atTop (Icc (-a) a) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [Heisenberg.uniform s hc a hi n m ‖x‖ ‖y‖ he] with N hN t ht
  rw [dist_comm,dist_eq_norm]
  exact hN b x y t hx hy le_rfl le_rfl (abs_le.mpr ht)

private theorem conjugate_prediction (s c : ℝ) (i : Site) (b : Bool) (t : ℝ)
    (hx : ParticleCap x n) (hy : ParticleCap y m) :
    conj (Heisenberg.prediction s c i (!b) n y x t) =
      waveDen (gain s c i) t/2 * ⟪x,creation (.inr (i,!b)) m 0 y⟫_ℂ +
        conj (waveNum (gain s c i) t)/2 * ⟪x,annihilation (.inr (i,b)) m y⟫_ℂ := by
  rw [← Heisenberg.prediction_agree s c i (!b) y t hx (N:=n+m) (by omega)]
  simp only [Heisenberg.prediction,map_add,map_mul,map_div₀,map_ofNat,
    starRingEnd_self_apply,Bool.not_not,inner_conj_symm]
  rw [← ContinuousLinearMap.adjoint_inner_right,annihilation_adjoint,
    ← ContinuousLinearMap.adjoint_inner_right (creation _ _ _),
    Heisenberg.creation_agree _ hy (by omega)]
  exact congrArg (fun W => waveDen (gain s c i) t / 2 * ⟪x,creation (.inr (i,!b)) m 0 y⟫_ℂ +
    conj (waveNum (gain s c i) t)/2 * ⟪x,W⟫_ℂ)
      (Heisenberg.annihilation_agree (.inr (i,b)) hy (N:=n+m) (by omega))

/-- The second row, for the creation operator at opposite sign. -/
theorem heisenberg_creation (s : ℝ) (hc : c ≠ 0) (a : ℝ) (hi : i ∈ A) (b : Bool)
    (hx : ParticleCap x n) (hy : ParticleCap y m) :
    TendstoUniformlyOn
      (fun N t => ⟪(corePath s c A N).evolve 1 0 t x,
        creation (.inr (i,!b)) N 0 ((corePath s c A N).evolve 1 0 t y)⟫_ℂ)
      (fun t => waveDen (gain s c i) t/2 * ⟪x,creation (.inr (i,!b)) m 0 y⟫_ℂ +
        conj (waveNum (gain s c i) t)/2 * ⟪x,annihilation (.inr (i,b)) m y⟫_ℂ)
      atTop (Icc (-a) a) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [Heisenberg.uniform s hc a hi m n ‖y‖ ‖x‖ he] with N hN t ht
  rw [dist_comm,dist_eq_norm,← Heisenberg.swapped,← conjugate_prediction s c i b t hx hy,
    ← map_sub,Complex.norm_conj]
  exact hN (!b) y x t hy hx le_rfl le_rfl (abs_le.mpr ht)

#print axioms heisenberg
#print axioms heisenberg_creation

end ADM.Quantum.Osgood.Quadratic
