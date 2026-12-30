import TorusGravitonAverage

/-! # A physical mean shift and its commutator noise -/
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

variable {B : Site → End}

theorem power_diff {D : End} (hd : ‖D‖ ≤ 1) (hx : ‖x‖ = 1) :
    ev x (D * D.adjoint - D.adjoint * D) ≤ 1 := by
  have ha : ‖D.adjoint‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map D).le.trans hd
  have hn := D.adjoint.le_of_opNorm_le ha x
  rw [hx,one_mul] at hn
  rw [← diff_sq D x 0]
  simp only [map_zero,zero_smul,sub_zero]
  nlinarith only [sq_nonneg ‖D x‖,hn,norm_nonneg (D.adjoint x)]

theorem comm_cost (hS : S.Nonempty) (hx : ‖x‖ = 1)
    (hb : ∀ i ∈ S, ‖B i‖ ≤ 1)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Commute (B i) (B j).adjoint) :
    let D := collective S B
    ev x (D * D.adjoint - D.adjoint * D) ≤ (S.card:ℝ)⁻¹ := by
  have hp : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have h : ev x (∑ i ∈ S, (B i * (B i).adjoint - (B i).adjoint * B i)) ≤ S.card := by
    rw [map_sum]
    refine (Finset.sum_le_sum fun i hi => power_diff (hb i hi) hx).trans_eq ?_
    simp
  dsimp only [collective]
  rw [map_smulₛₗ,Complex.conj_ofReal,Sample.mix,Sample.mix,map_sub,ev_real,ev_real,ev_real,ev_real,
    ← mul_sub,← mul_sub,← map_sub,collective_comm S B hc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (inv_nonneg.mpr hp.le)) (inv_nonneg.mpr hp.le)).trans_eq ?_
  rw [inv_mul_cancel₀ hp.ne',mul_one]

#print axioms power_diff
#print axioms comm_cost

def mean (S : Finset Site) (f : Site → ℂ) := (↑((S.card:ℝ)⁻¹) : ℂ) * ∑ i ∈ S, f i

theorem collective_error (hS : S.Nonempty) {f : Site → ℂ}
    (hr : ∀ i ∈ S, ‖B i x - f i • x‖ ≤ ε) :
    ‖collective S B x - mean S f • x‖ ≤ ε := by
  have hp : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have he : ‖∑ i ∈ S, (B i x - f i • x)‖ ≤ (S.card:ℝ) * ε := calc
    _ ≤ ∑ i ∈ S, ‖B i x - f i • x‖ := norm_sum_le S _
    _ ≤ ∑ _i ∈ S, ε := Finset.sum_le_sum hr
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  rw [collective,mean,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    mul_smul,Finset.sum_smul,← smul_sub,← Finset.sum_sub_distrib,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le)]
  refine (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hp.le)).trans_eq ?_
  rw [← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]

#print axioms collective_error

end ADM.Quantum.Osgood.Pair
