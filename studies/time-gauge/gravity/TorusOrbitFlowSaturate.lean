import TorusOrbitFlowShears

/-! # Equivariant replacement of a finite observable on a compact set -/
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

open AntiWick.Infinite
open LatticeCharge (Site)
open TorusQuantum (Mode)
open TorusAtlas.Clip (time time_mem rawQ_cont rawP_cont check_cont)
variable {R : Finset Site} {B : Detector} {H : Probe (Mode R)} {frame : ScaleTT.Frame}

open TorusAtlas (State shearUnit)
open TorusAtlas.Clip (single single_le identity_on ProfileReduction)
open scoped ContDiff
variable {x p : ℝ → Coord} {g : Fin 5} {t r : ℝ}

open TorusAtlas.Clip (factor factor_pos factor_smooth radial_le)
variable {κ : Type} [Fintype κ] {f : (κ → ℂ) → ℝ}

def saturate (r : ℝ) (z : κ → ℂ) : κ → ℂ :=
  fun i => TorusAtlas.Clip.factor (‖z i‖^2/r^2) • z i

theorem saturate_smooth (r : ℝ) :
    ContDiff ℝ 2 (saturate r : (κ → ℂ) → κ → ℂ) := by
  refine contDiff_pi.mpr fun i => ?_
  have h : ContDiff ℝ 2 (fun z : κ → ℂ => ‖z i‖^2 / r^2) :=
    ((contDiff_apply ℝ ℂ i).norm_sq ℝ).div_const _
  exact ((factor_smooth.of_le (WithTop.coe_le_coe.mpr
    (le_top : (2 : ℕ∞) ≤ ⊤))).comp h).smul (contDiff_apply ℝ ℂ i)

theorem saturate_cap (hr : 0 < r) :
    ∃ M : ℝ, JetCap univ (saturate r : (κ → ℂ) → κ → ℂ) M 1 := by
  have h : ProfileReduction (saturate r : (κ → ℂ) → κ → ℂ) := by
    refine ProfileReduction.pi (f:=fun (_ : κ) (y : ℂ) => TorusAtlas.Clip.factor (‖y‖^2/r^2) • y) fun _ => ?_
    refine ProfileReduction.radial (Q:=fun x : ℂ => ‖x‖^2 / r^2) (by fun_prop) ?_ r hr.le ?_
    · intro k y
      simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_div_assoc]
    · intro y hy
      refine le_of_sq_le_sq ?_ hr.le
      simpa only [one_mul] using (div_le_iff₀ (pow_pos hr 2)).mp hy
  obtain ⟨M,hM⟩ := h.bounded (saturate_smooth r)
  refine ⟨M,(norm_nonneg _).trans (hM 0).1,zero_le_one,
     fun _ _ => (saturate_smooth r).contDiffAt,?_,?_⟩
  · exact fun z _ => by simpa only [mul_one] using (hM z).1
  · exact fun z _ => by simpa only [one_pow,mul_one] using (hM z).2

theorem saturate_bound (hr : 0 < r) (z : κ → ℂ) :
    saturate r z ∈ Metric.closedBall 0 r := by
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg hr.le).mpr fun i => ?_
  apply le_of_sq_le_sq _ hr.le
  simp only [saturate,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  exact radial_le hr

theorem saturate_eq (hr : 0 < r) {z : κ → ℂ} (hz : ‖z‖ < r/2) :
    saturate r z = z := by
  funext i
  have h := pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z i).trans hz.le) 2
  have e : ‖z i‖^2/r^2 ≤ 1/4 := (div_le_iff₀ (pow_pos hr 2)).mpr (by linarith)
  simp only [saturate,TorusAtlas.Clip.inner e,one_smul]

omit [Fintype κ] in
theorem saturate_turn (weights : κ → ℝ) (t r : ℝ) (z : κ → ℂ) :
    saturate r (turn weights t z) = turn weights t (saturate r z) := by
  funext i
  simp [saturate,turn,Bargmann.phase_norm]
  ring

#print axioms saturate_cap
#print axioms saturate_turn
end ADM.Quantum.Osgood
