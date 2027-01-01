import TorusCanonicalSwitchContrast
/-! # A single fixed superposition rules out every scalar reading -/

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

open Pair (timeMeter Matched run)
open Pair.Sample (signal)
open AntiWick.Infinite.Quadrature.Scale (atom atom_unit orthogonal)

private theorem compare {K : End} (hs : IsSelfAdjoint K)
    (V : Physical) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hm : ‖⟪vacuum,x⟫_ℂ‖^2 = 1/2)
    (he : 0 < ε) (hr : |r| ≤ 1) (ht : 8 * ε ≤ |t|)
    (h₁ : ‖V.symm (K (V x)) - (t : ℂ) • effect vacuum x‖ < ε)
    (h₂ : ‖K y - (r:ℂ) • y‖ < ε) :
    ε^2 ≤ gap K (V x) y := by
  have ha : 3 * ε ≤ ‖K (V x) - (r:ℂ) • V x‖ := by
    have hh := norm_sub_le_norm_sub_add_norm_sub ((t:ℂ) • effect vacuum x)
      (V.symm (K (V x))) ((r:ℂ) • x)
    rw [norm_sub_rev _ (V.symm _)] at hh
    have heq : ‖V.symm (K (V x)) - (r:ℂ) • x‖ = ‖K (V x) - (r:ℂ) • V x‖ := by
      rw [← V.norm_map (_-_),map_sub,map_smul,V.apply_symm_apply]
    rw [heq] at hh
    linarith only [ht,hh,half_gap hx hm t r,h₁]
  have h₃ := contrast hs ((V.norm_map _).trans hx) hy hr
  linarith only [h₃,pow_le_pow_left₀ (by positivity) ha 2,
    pow_le_pow_left₀ (norm_nonneg _) h₂.le 2,sq_nonneg ε]

def superposition (g : Fin 5) := TorusRead.balanced vacuum (atom g 1) 1

theorem superposition_unit (g : Fin 5) : ‖superposition g‖ = 1 :=
  TorusRead.balanced_unit vacuum_unit (atom_unit g 1)
    (orthogonal g (n:=0) (k:=1) (by decide)) (norm_one)

theorem superposition_half (g : Fin 5) : ‖⟪vacuum,superposition g⟫_ℂ‖^2 = 1/2 :=
  TorusRead.balanced_probability vacuum_unit
    (show ⟪vacuum,atom g 1⟫_ℂ = 0 from orthogonal g (n:=0) (k:=1) (by decide)) 1

private theorem tm_sa (h : ℝ) : IsSelfAdjoint (timeMeter h) := Pair.reader_sa _

attribute [local irreducible] Pair.level Pair.timeMeter clock Pair.run

theorem single (w : Window u a) (ρ : TorusQuantum.Width)
    (hx : ‖x‖ = 1) (hf : ‖⟪vacuum,x⟫_ℂ‖^2 = 1/2) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ r : ℝ, |r| ≤ a →
      (δ/(8 * Real.cosh a ^ 2))^2 ≤
        gap (timeMeter h) (clock β ρ w h t x) (run β ρ w x h r) := by
  let e := δ / (8 * Real.cosh a ^ 2)
  have he : 0 < e := by unfold e; positivity
  filter_upwards [meter_limit w ρ hx he,Pair.strong w ρ hx he] with h h₁ h₂ β hm t ht hu r hr
  have hg := Pair.Sample.signal_gap hu (show |(0:ℝ)| ≤ a by rw [abs_zero];exact w.pos.le)
  rw [sub_zero,show signal 0 = 0 by simp [signal],sub_zero] at hg
  have hb : 8 * e ≤ |signal t| := by
    rw [show 8 * e = δ/Real.cosh a^2 by unfold e; ring]
    apply (div_le_iff₀ (sq_pos_of_pos (Real.cosh_pos _))).mpr
    rw [mul_comm]
    exact ht.trans hg
  have hy : ‖run β ρ w x h r‖ = 1 := by
    unfold run
    exact ((clockU (atPlanck β h) ρ w r).norm_map x).trans hx
  exact compare (tm_sa h) (clock β ρ w h t) hx hy hf he (Pair.Sequence.signal_bounded r)
    hb (h₁ β hm t hu) (h₂ β hm r hr)

#print axioms superposition_unit
#print axioms superposition_half
#print axioms single

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
