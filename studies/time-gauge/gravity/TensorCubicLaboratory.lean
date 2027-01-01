import TensorCubicProtocol
import TensorCubicGenerating

/-! # Interference on unitary preparations with the integrated cubic as generator -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

namespace Readout
open Binary
open scoped ComplexConjugate

variable (e : Catalog)

theorem from_derivative (h : Bump s t f) (hc : c ≠ 0)
    {Y : ℝ → fixed e} (hu : ∀ α, ‖Y α‖ = 1) (h₀ : Y 0 = Torus.state e c t)
    (hd : HasDerivAt Y (pulse e s t c t f) 0) : Trials e s t c f Y := by
  refine ⟨hu,h₀,?_,fun g => ?_⟩
  · have hl := (tendsto_const_nhds (x:=Torus.state e c t)).inner (𝕜 := ℂ) hd.continuousAt.tendsto
    rw [h₀,self_eq (Torus.unit e c t)] at hl
    exact hl
  rw [← Bump.read_transition e t h hc]
  have hv : ⟪g.excited e c t,Torus.state e c t⟫_ℂ = 0 := by
    rw [← inner_conj_symm,excited_perp e t c g,map_zero]
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  have hl := (tendsto_const_nhds (x:=g.excited e c t)).inner (𝕜 := ℂ) hd
  apply hl.congr'
  filter_upwards with a
  rw [← Complex.coe_smul]
  simp only [zero_add,h₀,inner_smul_right,inner_sub_right,hv,sub_zero,
    Complex.ofReal_inv,div_eq_inv_mul]

theorem cayley_trials (h : Drive s t c f) :
    Trials e s t c f (fun α => h.unitary e t α (Torus.state e c t)) :=
  from_derivative e h.toBump h.ne
    (fun α => ((h.unitary e t α).norm_map _).trans (Torus.unit _ _ _))
    (h.start _ _ _) (h.reads e t)

namespace Scale.Protocol

variable {g : Triad} (P : Protocol g)

theorem physical (hc : c ≠ 0) (h : History s t (P.applied e c)) :
    Drive s t c (P.applied e c) := by
  refine ⟨h.toBump,hc,fun r => ?_⟩
  rw [P.signal,schedule,control,shape,Complex.conj_ofReal]

theorem exact_read (hc : c ≠ 0) (h : History s t (P.applied e c)) :
    P.report e (fun α => (P.physical e hc h).unitary e t α (Torus.state e c t)) = (c,t) :=
  P.reads e hc h (cayley_trials e _)

end Scale.Protocol

#print axioms from_derivative
#print axioms cayley_trials
#print axioms Scale.Protocol.exact_read

end Readout

end Window

end ADM.Quantum.HJ.TensorCubic
