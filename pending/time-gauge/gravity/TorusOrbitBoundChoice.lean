import TorusOrbitBoundJets

/-! # Derivative sharing for smooth minima -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

variable {x y u₁ u₂ x' y' : ℝ}
open scoped ContDiff

theorem soft_smooth (hd : 0 < δ) :
    ContDiff ℝ 2 (fun z : ℝ × ℝ => soft δ z.1 z.2) := by
  have h : ContDiff ℝ 2 (fun z : ℝ × ℝ => (z.1-z.2)^2+δ^2) := by fun_prop
  exact (((contDiff_fst.add contDiff_snd).add contDiff_const).sub
    (h.sqrt (fun _ => by positivity))).div_const _

theorem share_cont (hd : 0 < δ) :
    Continuous (fun z : ℝ × ℝ => share δ z.1 z.2) := by
  unfold share
  have h : Continuous (fun z : ℝ × ℝ => gap δ z.1 z.2) := by unfold gap; fun_prop
  exact (continuous_const.sub ((continuous_fst.sub continuous_snd).div h
    (fun z => (hd.trans_le (gap_base δ z.1 z.2)).ne'))).div_const _

theorem soft_deriv (hd : 0 < δ) {v m : ℝ → ℝ}
    (hv : HasDerivAt v x t) (hm : HasDerivAt m y t) :
    HasDerivAt (fun l => soft δ (v l) (m l))
      (share δ (v t) (m t) * x + (1-share δ (v t) (m t)) * y) t := by
  have h : (v t-m t)^2 + δ^2 ≠ 0 := by positivity
  have e := ((((hv.add hm).add_const δ).sub
    ((((hv.sub hm).pow 2).add_const (δ^2)).sqrt h)).div_const 2)
  apply e.congr_deriv
  have hh := hd.trans_le (gap_base δ (v t) (m t))
  simp only [gap] at hh
  simp only [share,gap,Pi.pow_apply,Pi.sub_apply]
  field_simp
  ring

theorem soft_jet (hd : 0 < δ) (K : ℝ) :
    ∃ N, JetCap (Metric.closedBall (0 : ℝ × ℝ) K)
      (fun z => soft δ z.1 z.2) N 1 :=
  JetCap.compact (isCompact_closedBall _ _) (fun _ _ => (soft_smooth hd).contDiffAt)

theorem share_error (hd : 0 < δ) (x y : ℝ) {A B : ℝ}
    (hx : |u₁| ≤ A) (hy : |u₂| ≤ B) :
    |share δ x y * u₁ + (1-share δ x y) * u₂| ≤
      share δ x y * A + (1-share δ x y) * B := by
  obtain ⟨hl,hu⟩ := share_range hd x y
  have hu' := sub_nonneg.mpr hu
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hl,abs_of_nonneg hu']
  exact add_le_add (mul_le_mul_of_nonneg_left hx hl) (mul_le_mul_of_nonneg_left hy hu')

#print axioms soft_deriv
#print axioms share_error
end ADM.Quantum.Osgood
