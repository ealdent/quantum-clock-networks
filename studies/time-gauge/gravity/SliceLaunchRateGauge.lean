import SliceLaunchRateData

/-! # The Hamiltonian constraint and the trace gauge fix the initial lapse -/
noncomputable section
namespace ADM.Slice.LaunchRate
open Filter Set Quantum
open Quantum.TorusAtlas (Atlas Gauge Ball)
open Quantum.TorusAtlas.Homogeneous (datum datum_eq Pure)
open Quantum.Motion (Launch)
open TorusSpace (R eval)
open Real (exp)
open scoped Topology
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1350000

variable {s c a p p₁ p₂ T ε T₁ ε₁ T₂ ε₂ : ℝ} {j j₁ j₂ : Fin 5} {u : Atlas s c}
  {γ γ₁ γ₂ : ℝ → TorusAtlas.State}

open TorusSpace
open TorusModuli (basis uniform_probe)
open TorusAtlas.Homogeneous (datum_pure)
open LatticeLift (pair_rate rate_pair kin)
open LatticeChart (shifted shifted_add shifted_scale delta_trace)
variable {d : TorusAtlas.State}
variable {r : ℝ}

theorem flat_weight : (g (flat 0)).w = 1 := by
  simpa [HJ.origin_volume] using (g (flat 0)).volume

theorem trace_equation (hd : Ball s u.t d) (he : d = datum s j p)
    (hm : u.P d = (exp (-(2*s))*p) • basis j + r • (ADM.delta : Tensor R)) :
    3*c*r = exp (-s)*(2*(exp (-(2*s))*p)^2 - 3*r^2) := by
  have h := u.scalar hd
  rw [LatticeChart.scalarEq,initial_core hd he,initial_time he,flat_q,flat_weight,one_mul,
    Metric.ric,HJ.origin_ricci,pair_zero,mul_zero,sub_zero,sub_eq_zero] at h
  have heq := congrArg (eval (0:Point)) h
  rw [trace_value hm,map_smul,kinetic_value hm,smul_eq_mul] at heq
  have hc := u.branch
  field_simp at heq
  linarith only [heq]

theorem speed_form (hd : Ball s u.t d) (he : d = datum s j p) (b : Gauge u) :
    b.speed d = b.N d • ((-c/2 : ℝ) • (ADM.delta : Tensor R) +
      exp (-s) • ((2:ℝ) • u.P d - pair ADM.delta (u.P d) • (ADM.delta : Tensor R))) -
       (2:ℝ) • (ADM.delta : Tensor R) := by
  have hp : Pure d := he.symm ▸ datum_pure _ _ _
  have hx : lie chart (0 : Vec R) (ADM.delta : Tensor R) = 0 := by funext i j; simp [lie]
  rw [Gauge.speed,TorusAtlas.residual,initial_shape hd he,add_zero,(hp.gauge hd b).2,
    hx,add_zero,TorusMetric.drift,TorusMetric.bend,initial_core hd he,initial_time he,flat_weight,one_smul,
    TorusMetric.normal,flat_q,delta_both]

theorem lapse_trace (hd : Ball s u.t d) (he : d = datum s j p)
    (hm : u.P d = (exp (-(2*s))*p) • basis j + r • (ADM.delta : Tensor R))
    (b : Gauge u) (x : Point) :
    (c + 2*exp (-s)*r) * eval x (b.N d) = -4 := by
  have h := congrArg (eval x) (b.isFree hd).trace
  rw [speed_form hd he,pair_sub,pair_mul,pair_add,pair_rate,pair_rate,pair_rate,
    pair_sub,pair_rate,pair_mul,delta_trace] at h
  simp only [map_zero,map_sub,map_mul,map_add,map_smul,map_ofNat,trace_value hm,smul_eq_mul] at h
  linarith only [h]

theorem lapse_square (hd : Ball s u.t d) (he : d = datum s j p)
    (b : Gauge u) (x : Point) :
    rate s c p ^ 2 * (eval x (b.N d))^2 = 1 := by
  obtain ⟨r,hm⟩ := momentum_form hd he
  have ht := trace_equation hd he hm
  have hl := lapse_trace hd he hm b x
  have hw : (c+2*exp (-s)*r)^2 = 16 * rate s c p ^ 2 := by
    rw [rate_sq,show -(6*s) = (-s + -s) + (-(2*s) + -(2*s)) by ring,
      Real.exp_add,Real.exp_add,Real.exp_add]
    linear_combination (4/3)*exp (-s)*ht
  have h := congrArg (fun a : ℝ => a^2) hl
  dsimp only at h
  rw [mul_pow,hw] at h
  linarith only [h]

theorem initial_lapse (hd : Ball s u.t d) (he : d = datum s j p)
    (b : Gauge u) (x : Point) : |eval x (b.N d)|⁻¹ = rate s c p := by
  have hp := rate_pos s u.branch p
  have h := lapse_square hd he b x
  rw [← mul_pow,← sq_abs] at h
  have hm : |rate s c p * eval x (b.N d)| = 1 :=
    (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rwa [one_pow])
  rw [abs_mul,abs_of_pos hp] at hm
  exact (eq_inv_of_mul_eq_one_left hm).symm

#print axioms trace_equation
#print axioms speed_form
#print axioms lapse_trace
#print axioms lapse_square
#print axioms initial_lapse
end ADM.Slice.LaunchRate
