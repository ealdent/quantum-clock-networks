import TorusBoundaryVariation
import TorusRaySpectrum

/-! # A full unit-circle spectrum once the scale separation exceeds a multiple of ℏ -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (third third_cont inject inject_derivative inject_origin third_of_force)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable {S : Finset Site}

open AntiWick.Infinite (neutral)
open AntiWick.Infinite.Ray (Approx phase_approx circle_spectrum)
open Saturation (profile profile_mem)
variable {i j k : Site} {σ r t κ : ℝ}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

theorem profile_approx (ha : Window u a) (h : r ≤ t) (hc : ∀ v ∈ Icc r t, |v-s| ≤ a)
    (U V : Site → ℝ) (hu : ∀ l, (U l)^2 = 1) (hv : ∀ l, (V l)^2 = 1) (k : Site) (θ : ℝ) :
    Approx ((continuum b ρ ha).U κ r t)
      (Complex.exp (-Complex.I * (κ:ℂ) * (action ha r t k U V θ : ℂ))) := by
  obtain ⟨w,hw,he⟩ := Saturation.saturates b ρ ha U V (orbitAxis k θ) hu hv (orbit_unit k θ)
  let F := profile ha.pos U V (orbitAxis k θ)
  have hf : Continuous F := by
    unfold F profile
    exact continuous_id.prodMk continuous_const
  have hm : ∀ l ∈ Icc r t, F l ∈ domain s a :=
    fun l hl => profile_mem ha.pos U V (orbitAxis k θ) (hc l hl)
  have hh := (weaken.continuous.comp hf).continuousOn (s:=Icc r t)
  have hcont : ContinuousOn (fun v => u.H (F v)) (Icc r t) :=
    ha.cont.comp hh (fun v hv' => mem_compactSet (hm v hv'))
  exact phase_approx (continuum b ρ ha) κ h _ hcont
    (profile_residual b ρ ha hc F hm hh w hw he)

def Full (ha : Window u a) (r t : ℝ) :=
  let U := (continuum b ρ ha).U (rate b c) r t
  (∀ z : ℂ, ‖z‖ = 1 → Approx U z) ∧ spectrum ℂ U = Metric.sphere 0 1 ∧ ∀ z : ℂ, ‖U - z • (1 : ↥neutral →L[ℂ] ↥neutral)‖ = 1 + ‖z‖

theorem spectrum_window (hs : Signed u a i j k σ) :
    ∃ C > 0, ∀ (b : ScaleTT.Frame) (ρ : TorusQuantum.Width),
      ∀ r ∈ Icc (s-a) (s+a), ∀ t ∈ Icc (s-a) (s+a),
        C * b.hbar ≤ t-r → Full b ρ hs.window r t := by
  obtain ⟨d,hd,he⟩ := variation hs
  let g := |(-4:ℝ)/c|
  have hg : 0 < g := abs_pos.mpr (div_ne_zero (by norm_num) u.branch)
  let C := 2 * Real.pi / (g*d)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro b ρ r hr t ht h
  have hl : r < t := sub_pos.mp ((mul_pos hC b.hbar_pos).trans_le h)
  obtain ⟨U,V,hu,hv,hgap⟩ := he r hr t ht hl
  have hc := inside hr ht
  have hcont := action_cont hs.window hl.le hc k U V
  have hp := profile_approx b ρ hs.window hl.le hc U V hu hv k (κ:=rate b c)
  suffices hw : 2 * Real.pi ≤ |rate b c| * |action hs.window r t k U V Real.pi -
      action hs.window r t k U V 0| by
    exact ⟨AntiWick.Infinite.Ray.circle _ hcont hp hw,
      circle_spectrum (continuum b ρ hs.window) (rate b c) r t _ hcont hp hw⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hgap (abs_nonneg _))
  have hb := b.hbar_pos
  rw [rate,abs_div,abs_of_pos hb]
  change 2 * Real.pi ≤ g / b.hbar * (d * (t-r))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h hd.le) (by positivity : 0 ≤ g / b.hbar))
  exact le_of_eq (by unfold C; field_simp)

#print axioms profile_approx
#print axioms spectrum_window

end ADM.Quantum.TorusAtlas.Clip.Boundary
