import TorusGravitonShift
import TorusGravitonSampleFixed

/-! # A precision bound independent of correlations among the measured waves -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
open Fluct (Family)
open AntiWick.Infinite (Space)
variable {k T : ℝ} {i : Site} {R : Family}

open AntiWick.Infinite (End)
open Sample (ev ev_eq ev_real Hilbert)
variable {N : ℕ} {x : Hilbert} {y ε : ℝ}

def collective (S : Finset Site) (B : Site → End) : End :=
  (↑((S.card:ℝ)⁻¹):ℂ) • ∑ i ∈ S, B i

def quadrature (D : End) : End := ((1/2 : ℝ):ℂ) • (D + D.adjoint)

theorem quadrature_sa (D : End) : IsSelfAdjoint (quadrature D) := by
  unfold IsSelfAdjoint quadrature
  rw [ContinuousLinearMap.star_eq_adjoint,map_smulₛₗ,Complex.conj_ofReal,map_add,
    ContinuousLinearMap.adjoint_adjoint,add_comm]

theorem quadrature_norm {D : End} (h : ‖D‖ ≤ 1) : ‖quadrature D‖ ≤ 1 := by
  refine (quadrature D).opNorm_le_bound zero_le_one fun x => ?_
  have ha : ‖D.adjoint‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map D).le.trans h
  have h' := (norm_add_le (D x) (D.adjoint x)).trans
    (add_le_add (D.le_of_opNorm_le h x) (D.adjoint.le_of_opNorm_le ha x))
  rw [quadrature,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith only [h']

theorem collective_norm (S : Finset Site) (B : Site → End)
    (hb : ∀ i ∈ S, ‖B i‖ ≤ 1) : ‖collective S B‖ ≤ 1 := by
  refine (collective S B).opNorm_le_bound zero_le_one fun x => ?_
  rw [collective,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have he : ‖∑ i ∈ S, B i x‖ ≤ (S.card:ℝ) * (1 * ‖x‖) := calc
    _ ≤ ∑ i ∈ S, ‖B i x‖ := norm_sum_le S _
    _ ≤ ∑ _i ∈ S, 1 * ‖x‖ := Finset.sum_le_sum fun i hi =>
      (B i).le_of_opNorm_le (hb i hi) x
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  by_cases h0 : S.card = 0
  · simp [h0]
  · rw [← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast h0 : (S.card:ℝ) ≠ 0),one_mul]

theorem diff_sq (D : End) (x : Hilbert) (z : ℂ) :
    ‖D.adjoint x - conj z • x‖ ^ 2 - ‖D x - z • x‖ ^ 2 =
      ev x (D * D.adjoint - D.adjoint * D) := by
  have hx : (⟪D.adjoint x,conj z • x⟫_ℂ).re = (⟪D x,z • x⟫_ℂ).re := by
    rw [inner_smul_right,inner_smul_right,ContinuousLinearMap.adjoint_inner_left,
      ← inner_conj_symm x (D x),← map_mul,Complex.conj_re]
  have hd (K : End) : ev x (K.adjoint * K) = ‖K x‖ ^ 2 := by
    change (⟪x,K.adjoint (K x)⟫_ℂ).re = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) _
  have hd' := hd (D.adjoint)
  rw [ContinuousLinearMap.adjoint_adjoint] at hd'
  rw [map_sub,hd,hd',norm_sub_sq (𝕜:=ℂ),norm_sub_sq (𝕜:=ℂ)]
  change (‖D.adjoint x‖^2 - 2 * (⟪D.adjoint x,conj z • x⟫_ℂ).re + ‖conj z • x‖^2) -
    (‖D x‖^2 - 2 * (⟪D x,z • x⟫_ℂ).re + ‖z • x‖^2) = _
  rw [hx,norm_smul,norm_smul,RCLike.norm_conj]
  ring

theorem collective_comm (S : Finset Site) (B : Site → End)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Commute (B i) (B j).adjoint) :
    let D := ∑ i ∈ S, B i
    D * D.adjoint - D.adjoint * D =
      ∑ i ∈ S, (B i * (B i).adjoint - (B i).adjoint * B i) := by
  classical
  dsimp only
  rw [map_sum,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_eq_single_of_mem i hi fun j hj h => sub_eq_zero.mpr
    (hc i hi j hj (Ne.symm h)).eq

#print axioms quadrature_sa
#print axioms quadrature_norm
#print axioms collective_norm
#print axioms diff_sq
#print axioms collective_comm

end ADM.Quantum.Osgood.Pair
