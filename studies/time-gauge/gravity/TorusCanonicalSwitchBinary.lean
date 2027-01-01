import TorusCanonicalSwitchMeter
import TorusCanonicalStationaryEffects
/-! # A two-outcome experiment on the switched state -/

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

open Pair (Matched timeMeter)
open Pair.Sample (signal ev_eq ev_one ev_real yes measurement)

def detector (h : ℝ) : Fin 2 → End := measurement (timeMeter h) 1

theorem detector_valid (h : ℝ) : IsPOVM (detector h) :=
  Pair.Sample.povm (Pair.reader_sa _) (Pair.reader_norm _) _

def probability (h : ℝ) (x : ↥neutral) : ℝ := ev x (detector h 1)

theorem probability_formula (h : ℝ) (hx : ‖x‖ = 1) :
    probability h x = (1 + ev x (timeMeter h)) / 2 := by
  have hd : detector h 1 = yes (timeMeter h) := by
    change Pair.Sample.effect _ 1 1 = _
    simp [Pair.Sample.effect]
  rw [probability,hd,yes,ev_real,map_add,ev_one,hx]
  ring

private theorem prob_bound {V : Physical} {g : ℝ} (hx : ‖x‖ = 1)
    (he : ‖V.symm (timeMeter h (V x)) - y‖ < ε) (hy : (⟪x,y⟫_ℂ).re = g) :
    |probability h (V x) - (1+g)/2| < ε := by
  have hn := (Complex.abs_re_le_norm
    ⟪x,V.symm (timeMeter h (V x)) - y⟫_ℂ).trans (norm_inner_le_norm _ _)
  have hh := hn.trans_lt (by rwa [hx,one_mul] : ‖x‖ * ‖V.symm (timeMeter h (V x)) - y‖ < ε)
  rw [inner_sub_right,Complex.sub_re,hy,← V.inner_map_map x _,LinearIsometryEquiv.apply_symm_apply]
    at hh
  rw [probability_formula h ((V.norm_map _).trans hx),ev_eq]
  exact lt_of_le_of_lt (by
    rw [show (1 + (⟪V x,timeMeter h (V x)⟫_ℂ).re) / 2 - (1 + g) / 2 =
      ((⟪V x,timeMeter h (V x)⟫_ℂ).re - g)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_self (abs_nonneg _) (by norm_num)) hh

private theorem prob_effect (x : ↥neutral) (r : ℝ) :
    (⟪x,(r:ℂ) • TorusRead.effect vacuum x⟫_ℂ).re =
      r * ‖⟪vacuum,x⟫_ℂ‖^2 := by
  rw [inner_smul_right,TorusRead.expectation,← Complex.ofReal_mul,Complex.ofReal_re]
  rfl

private theorem prob_switch {V : Physical} (h : ℝ) (x : ↥neutral) (hx : ‖x‖ = 1) (r : ℝ)
    (h₁ : ‖V.symm (timeMeter h (V x)) - (r:ℂ) • TorusRead.effect vacuum x‖ < ε) :
    |probability h (V x) - (1 + r * ‖⟪vacuum,x⟫_ℂ‖^2)/2| < ε :=
  prob_bound (V:=V) hx h₁ (prob_effect x r)

attribute [local irreducible] Pair.level Pair.timeMeter clock in
theorem switched_prob (w : Window u a) (ρ : TorusQuantum.Width) (hx : ‖x‖ = 1)
    (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, |t| ≤ a →
      |probability h (clock β ρ w h t x) - (1 + signal t * ‖⟪vacuum,x⟫_ℂ‖^2)/2| < ε := by
  exact (meter_limit w ρ hx he).mono fun h hh β hm t ht =>
    prob_switch (ε:=ε) (V:=clock β ρ w h t) h x hx (signal t) (hh β hm t ht)

theorem scalar_prob (w : Window u a) (ρ : TorusQuantum.Width) (hx : ‖x‖ = 1)
    (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ r : ℝ, |r| ≤ a → |probability h (Pair.run β ρ w x h r) - (1 + signal r)/2| < ε := by
  filter_upwards [Pair.strong w ρ hx he] with h hh β hm r hr
  let V := clockU (atPlanck β h) ρ w r
  have hr' : ‖V.symm (timeMeter h (V x)) - (signal r:ℂ) • x‖ < ε := by
    rw [← V.norm_map (_ - _),map_sub,LinearIsometryEquiv.apply_symm_apply,map_smul]
    exact hh β hm r hr
  refine prob_bound hx hr' ?_
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K,hx]
  simp

#print axioms detector_valid
#print axioms probability_formula
#print axioms switched_prob
#print axioms scalar_prob

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
