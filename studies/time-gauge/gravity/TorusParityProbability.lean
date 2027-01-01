import TorusParityLaunch

/-! # Exact probabilities and their derivatives under a general self-adjoint dynamics -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveParity
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open InsideWave Short WaveRead AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

attribute [local instance] TorusUnitary.Path.realE

theorem chance_formula (k : Site) (x : ↥neutral) :
    chance k x = (‖x‖^2 + (⟪x,parity k x⟫_ℂ).re)/2 := by
  have he : ⟪projector k x,projector k x⟫_ℂ = ⟪x,projector k x⟫_ℂ := by
    rw [project_symm,idempotent]
  conv_rhs at he =>
    rw [project,inner_smul_right,inner_add_right,show (2:ℂ)⁻¹ = ((2⁻¹:ℝ):ℂ) by norm_num]
  have hr := congrArg Complex.re he
  have hnorm (z : ↥neutral) : (⟪z,z⟫_ℂ).re = ‖z‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) z).symm
  rw [hnorm,Complex.re_ofReal_mul,Complex.add_re,hnorm] at hr
  rw [chance,hr]
  ring

theorem chance_mem (k : Site) {x : ↥neutral} (hx : ‖x‖ = 1) :
    chance k x ∈ Icc 0 1 := by
  have hr : (⟪x,parity k x⟫_ℂ).re ≤ 1 :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (by
      rw [(parity k).norm_map,hx,one_mul]))
  refine ⟨sq_nonneg _,?_⟩
  rw [chance_formula,hx]
  linarith

theorem chance_deriv (k : Site) {x : ℝ → ↥neutral} {t : ℝ} {v : ↥neutral}
    (hx : HasDerivAt x v t) :
    HasDerivAt (fun r => chance k (x r)) (2 * (⟪projector k (x t),v⟫_ℂ).re) t := by
  have h := ((projector k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hx
  have hh : HasDerivAt (fun r => projector k (x r)) (projector k v) t := h
  have hm := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hh.inner ℂ hh)
  have he : (fun r => chance k (x r)) =
      Complex.reCLM ∘ (fun r => ⟪projector k (x r),projector k (x r)⟫_ℂ) := by
    funext r
    change _ = (⟪projector k (x r),projector k (x r)⟫_ℂ).re
    exact norm_sq_eq_re_inner (𝕜:=ℂ) _
  rw [he]
  refine hm.congr_deriv ?_
  change (⟪projector k (x t),projector k v⟫_ℂ + ⟪projector k v,projector k (x t)⟫_ℂ).re = _
  rw [← inner_conj_symm (projector k v),Complex.add_re,Complex.conj_re,← project_symm,idempotent]
  ring

#print axioms chance_formula
#print axioms chance_mem
#print axioms chance_deriv

end ADM.Quantum.TorusAtlas.Clip.WaveParity
