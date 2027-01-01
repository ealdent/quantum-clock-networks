import SliceFluxNormalBase

/-! # Variation of the spacelike margin at every spatial order -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum

set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}


variable {U : ℝ → R} {H : R}

theorem root_eq (h : Spacelike T) : root T = gap T * invRoot T := by
  rw [← root_sq h,sq,mul_assoc,cancel h,mul_one]

theorem gap_jet (hu : JetVariation U H) :
    JetVariation (fun s => gap (U s)) (-(2 * adv (normal (U 0)) H)) := by
  have hs (i : I) : JetVariation (fun s => normal (U s) i ^ 2)
      (2 * (normal (U 0) i * chart.d i H)) := by
    have hv := (hu.d i).mul (hu.d i)
    simp only [normal,sq]
    convert hv using 1
    ring
  have hp := (JetVariation.const 1).sub (((hs 0).add (hs 1)).add (hs 2))
  simpa only [gap,adv,mag,Fin.sum_univ_three,zero_sub,mul_add] using hp

theorem jet_space (h : Spacelike (U 0)) (hu : JetVariation U H) :
    ∀ᶠ s in 𝓝 (0:ℝ), Spacelike (U s) := by
  filter_upwards [(gap_jet hu).base.positive (gap_pos h)] with s hs
  intro x
  have hp := hs x
  rw [gap,map_sub,map_one] at hp
  exact sub_pos.mp hp

theorem invRoot_jet (h : Spacelike (U 0)) (hu : JetVariation U H) :
    JetVariation (fun s => invRoot (U s)) (invRoot (U 0)^3 * adv (normal (U 0)) H) := by
  have hp := (gap_jet hu).invSqrt (G:=fun s => invRoot (U s)) (gap_pos h) (by
    filter_upwards [jet_space h hu] with s hs
    intro x
    rw [invRoot_eval hs,root_eval hs])
  convert hp using 1
  apply eval_ext
  intro x
  simp only [map_mul,map_smul,map_neg,map_ofNat,smul_eq_mul]
  ring

theorem root_jet (h : Spacelike (U 0)) (hu : JetVariation U H) :
    JetVariation (fun s => root (U s)) (-(invRoot (U 0) * adv (normal (U 0)) H)) := by
  have hp := (gap_jet hu).mul (invRoot_jet h hu)
  have he : -(2 * adv (normal (U 0)) H) * invRoot (U 0) +
      gap (U 0) * (invRoot (U 0)^3 * adv (normal (U 0)) H) =
      -(invRoot (U 0) * adv (normal (U 0)) H) := by
    calc
      _ = (gap (U 0) * invRoot (U 0)^2 - 2) *
          (invRoot (U 0) * adv (normal (U 0)) H) := by ring
      _ = _ := by rw [cancel_sq h]; ring
  rw [he] at hp
  exact hp.congr ((jet_space h hu).mono fun _ hs => (root_eq hs).symm)

#print axioms gap_jet
#print axioms jet_space
#print axioms invRoot_jet
#print axioms root_jet
end ADM.Slice.GraphFlux.ProperNormal
