import SliceLaunchRateBase
import LatticeChartOrigin

/-! # The homogeneous constraint correction is purely isotropic -/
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

theorem initial_shape (hd : Ball s u.t d) (he : d = datum s j p) : u.X d = 0 := by
  rw [u.X_eq hd,he,datum_eq]
  exact map_zero _

theorem initial_core (hd : Ball s u.t d) (he : d = datum s j p) : u.core d = flat 0 := by
  apply Subtype.ext
  rw [← data_eq (u.core d),← data_eq (flat 0),u.metric,initial_shape hd he,
    u.phi,flat_q,add_zero]
  rfl

theorem initial_time (he : d = datum s j p) : d.1 = s := by rw [he,datum_eq]

theorem initial_free (hd : Ball s u.t d) (he : d = datum s j p) :
    u.K d = p • basis j := by
  rw [u.K_eq hd,he,datum_eq,TorusAtlas.frame_apply]
  simp only [map_zero,add_zero,TorusModuli.uniform_scale]
  rfl

theorem momentum_form (hd : Ball s u.t d) (he : d = datum s j p) :
    ∃ b : ℝ, u.P d = (exp (-(2*s))*p) • basis j + b • (ADM.delta : Tensor R) := by
  have hp : Pure d := he.symm ▸ datum_pure _ _ _
  obtain ⟨b,hb⟩ := (u.complement d).isotropic (by
    intro v
    have hm := hp.momentum_shift hd v
    rw [u.decoded_momentum hd,shifted_add,shifted_scale,Pure.frame_shift hp.2] at hm
    funext m n
    apply eval_ext
    intro x
    have h := congrArg (fun A : Tensor R => eval x (A m n)) hm
    simp only [Pi.add_apply,map_add] at h
    exact (add_left_cancel h).symm)
  exact ⟨b,by rw [Atlas.P,initial_time he,initial_free hd he,hb,smul_smul]⟩

theorem basis_trace (j : Fin 5) : pair ADM.delta (basis j) = 0 :=
  (uniform_probe _).trace

theorem basis_norm (j : Fin 5) (x : Point) : eval x (pair (basis j) (basis j)) = 1 := by
  have he : eval x (pair (basis j) (basis j)) =
      pair (TorusModuli.matrix (Pi.single j 1)) (TorusModuli.matrix (Pi.single j 1)) := by
    simp only [pair,basis,TorusModuli.uniform,map_sum,map_mul,map_smul,map_one,smul_eq_mul,mul_one]
  rw [he,TorusModuli.matrix_pair]
  simp [Pi.single_apply]

theorem trace_value {P : Tensor R} {b y : ℝ}
    (hP : P = y • basis j + b • (ADM.delta : Tensor R)) (x : Point) :
    eval x (pair ADM.delta P) = 3*b := by
  rw [hP,pair_add,pair_rate,pair_rate,basis_trace,delta_trace,smul_zero,zero_add,
    map_smul,map_ofNat,smul_eq_mul,mul_comm]

theorem kinetic_value {P : Tensor R} {b y : ℝ}
    (hP : P = y • basis j + b • (ADM.delta : Tensor R)) (x : Point) :
    eval x (kin ADM.delta P P) = y^2 - 3/2*b^2 := by
  rw [kin,delta_both,map_sub,map_mul,map_mul,trace_value hP,
    show eval x (half R) = 1/2 from rfl]
  have ht : pair (basis j) ADM.delta = 0 := (pair_comm _ _).trans (basis_trace j)
  simp only [hP,add_pair,pair_add,pair_rate,rate_pair,ht,basis_trace,delta_trace,
    smul_zero,zero_add,add_zero,map_add,map_smul,map_ofNat,smul_eq_mul,basis_norm]
  ring

#print axioms initial_core
#print axioms momentum_form
#print axioms kinetic_value
end ADM.Slice.LaunchRate
