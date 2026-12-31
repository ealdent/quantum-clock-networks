import TorusCanonicalSwitchLoss
import TorusCanonicalQuotient
import TorusGravitonStrong
import TorusGravitonSampleSeparation
/-! # The orbit separates uniformly from every fixed early state -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Switch
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusRead (effect effect_apply effect_selfAdjoint effect_idempotent)
open Pair.Sample (ev IsPOVM)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 850000
set_option maxRecDepth 3200
variable {s c a t r h δ ε : ℝ} {u : Atlas s c} {β : ScaleTT.Frame}
  {ρ : TorusQuantum.Width} {w : Window u a}
  {b p x y : ↥neutral}

open Pair (Matched run timeMeter)
open Pair.Sample (time_overlap signal)

theorem run_zero (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (x : ↥neutral) (h : ℝ) : run β ρ w x h 0 = x := by
  unfold run clockU
  rw [add_zero,TorusUnitary.Path.evolve_self]

theorem weak_pair (w : Window u a) (ρ : TorusQuantum.Width)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ‖⟪y,run β ρ w x h t⟫_ℂ‖ < ε := by
  let C := Real.cosh a ^ 2
  have hc : 0 < C := sq_pos_of_pos (Real.cosh_pos _)
  let e := δ * ε / (2 * C)
  have hp : 0 < e := by unfold e; positivity
  have ha : |(0:ℝ)| ≤ a := by rw [abs_zero]; exact w.pos.le
  filter_upwards [Pair.strong w ρ hy hp,Pair.strong w ρ hx hp] with h hi hj β hm t ht hu
  have h1 := hi β hm 0 ha
  rw [run_zero] at h1
  have h2 := hj β hm t hu
  have hn : ‖run β ρ w x h t‖ = 1 :=
    by unfold run; rw [LinearIsometryEquiv.norm_map,hx]
  have hb := time_overlap (show IsSelfAdjoint (timeMeter h) from Pair.reader_sa _)
    hy hn ha hu
  rw [sub_zero] at hb
  apply lt_of_mul_lt_mul_left _ hd.le
  refine (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans_lt (hb.trans_lt ?_)
  calc
    _ < C * (e+e) := mul_lt_mul_of_pos_left (add_lt_add h1 h2) hc
    _ = _ := by unfold e; field_simp; ring

/-- Separation uses the same clock on both vectors. The initial unit x can
be any fixed physical vector and the tested scale can depend on h. -/
theorem weak (w : Window u a) (ρ : TorusQuantum.Width) (hx : ‖x‖ = 1)
    (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ‖⟪Pair.state β ρ w h t,x⟫_ℂ‖ < ε := by
  filter_upwards [weak_pair w ρ vacuum_unit hx hd he] with h hh β hm t ht hu
  rw [norm_inner_symm]
  exact hh β hm t ht hu

#print axioms weak_pair
#print axioms run_zero
#print axioms weak

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
