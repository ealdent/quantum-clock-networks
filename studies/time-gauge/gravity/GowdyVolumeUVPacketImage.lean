import GowdyVolumeUVGaussian
import GowdyVolumeUVForecast

/-! # How the endpoint ambiguity acts on one full-support packet -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.GeometryTest
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History (Kin shift shift_ae)
open ArealFourier (fourier tensor tensor_norm tensor_ae)
open ArealWindow (law)
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Weyl (vacuum prefactor)
open Product (Op)

open Rigidity (Forecast)
open History (Dynamics)
variable {D E : Dynamics State} {τ : ℝ → ℝ} {a b : ℝ}

def packet : State := tensor vacuum Ω

theorem packet_norm : ‖packet‖ = 1 := by
  rw [packet,tensor_norm,Weyl.vacuum_norm,vacuum_unit,one_mul]

theorem accept_tensor (f : Weyl.H) : accept (tensor f Ω) = accept f := by
  rw [accept_eq,accept_eq]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [← ArealFree.W_shift, ArealFourier.W_tensor, ArealFourier.tensor_inner,
    inner_self_eq_norm_sq_to_K, vacuum_unit, RCLike.ofReal_one,one_pow,mul_one,
    ← ArealFree.W_scalar,ArealFree.W_shift]

theorem phase_error (hu : Propagates D.U) (hv : Propagates E.U) (a b : ℝ) :
    ∃ c : ℝ → ℂ, (∀ᵐ k : ℝ, ‖c k‖ = 1) ∧
      ∀ x : State, ∀ᵐ k : ℝ, E.U a b (D.U b a x) k = c k • x k := by
  obtain ⟨L,hL⟩ := (propagates_iff D.U).mp hu
  obtain ⟨M,hM⟩ := (propagates_iff E.U).mp hv
  refine ⟨fun k => M b k * conj (M a k) * (L a k * conj (L b k)),?_,?_⟩
  · filter_upwards [hM.unit b,hM.unit a,hL.unit a,hL.unit b] with k h1 h2 h3 h4
    simp only [norm_mul,Complex.norm_conj,h1,h2,h3,h4,one_mul]
  intro x
  filter_upwards [hM.action a b (D.U b a x),hL.action b a x] with k he hd
  rw [he,hd,map_smul,tower_comp,tower_self,smul_smul]

theorem packet_image (R : Op State) {c : ℝ → ℂ}
    (hc : ∀ᵐ k : ℝ, ‖c k‖ = 1) (hr : ∀ᵐ k : ℝ, R packet k = c k • packet k) :
    ∃ f : Weyl.H, R packet = tensor f Ω ∧ (∀ᵐ k : ℝ, f k = c k * vacuum k) ∧
      (∀ᵐ k : ℝ, ‖f k‖ = ‖vacuum k‖) := by
  let g := innerSL ℂ Ω
  let f := g.compLp (R packet)
  have he : ∀ᵐ k : ℝ, f k = c k * vacuum k := by
    filter_upwards [g.coeFn_compLp' (R packet),hr,tensor_ae vacuum Ω] with k h1 h2 h3
    change g.compLp (R packet) k = _
    rw [h1,h2,packet,h3,map_smul,map_smul]
    simp [g,inner_self_eq_norm_sq_to_K,vacuum_unit]
  refine ⟨f,?_,he,?_⟩
  · apply Lp.ext
    filter_upwards [he,hr,tensor_ae vacuum Ω,tensor_ae f Ω] with k h1 h2 h3 h4
    rw [h2,packet,h3,h4,h1,smul_smul]
  filter_upwards [he,hc] with k h1 h2
  rw [h1,norm_mul,h2,one_mul]

#print axioms packet_norm
#print axioms accept_tensor
#print axioms phase_error
#print axioms packet_image

end ADM.Gowdy.VolumeUV.GeometryTest
