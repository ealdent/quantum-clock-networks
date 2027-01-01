import TorusCanonicalSwitchBinary
/-! # No scalar relabeling of the old scale clock matches both outcomes -/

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

open AntiWick.Infinite.Quadrature.Scale
open Pair (Matched)
open Pair.Sample (signal)
attribute [local irreducible] Pair.level Pair.timeMeter clock probability Pair.run

private theorem scalar_bound {v w u z b c : ℝ} (h₁ : |v-(1+b)/2| < ε)
    (h₂ : |w-1/2| < ε) (h₃ : |u-(1+c)/2| < ε) (h₄ : |z-(1+c)/2| < ε) :
    |b|/2 ≤ |v-u| + |w-z| + 4*ε := by
  have l1 := abs_lt.mp h₁
  have l2 := abs_lt.mp h₂
  have l3 := abs_lt.mp h₃
  have l4 := abs_lt.mp h₄
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  apply abs_le.mpr
  constructor <;> linarith only [l1.1,l1.2,l2.1,l2.2,l3.1,l3.2,l4.1,l4.2,
    le_abs_self (v-u),neg_le_abs (v-u),le_abs_self (w-z),neg_le_abs (w-z)]

/-- The same yes/no test has a finite discrepancy on the vacuum and one
neutral shear quantum together. The alternative scalar reading r is arbitrary,
even dependent on the frame, scale and Planck parameter. -/
theorem no_scalar (w : Window u a) (ρ : TorusQuantum.Width) (g : Fin 5) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ r : ℝ, |r| ≤ a →
      δ / (4 * Real.cosh a ^ 2) ≤
        |probability h (clock β ρ w h t vacuum) -
          probability h (Pair.run β ρ w vacuum h r)| +
        |probability h (clock β ρ w h t (atom g 1)) -
          probability h (Pair.run β ρ w (atom g 1) h r)| := by
  let C := Real.cosh a ^ 2
  have hc : 0 < C := sq_pos_of_pos (Real.cosh_pos _)
  let e := δ / (16 * C)
  have he : 0 < e := by unfold e; positivity
  filter_upwards [switched_prob w ρ vacuum_unit he,
    switched_prob w ρ (atom_unit g 1) he,
    scalar_prob w ρ vacuum_unit he,scalar_prob w ρ (atom_unit g 1) he]
    with h h₁ h₂ h₃ h₄ β hm t ht hu r hr
  have hv := h₁ β hm t hu
  have hw := h₂ β hm t hu
  rw [inner_self_eq_norm_sq_to_K,vacuum_unit,RCLike.ofReal_one,one_pow,norm_one,one_pow,mul_one]
    at hv
  rw [show ⟪vacuum,atom g 1⟫_ℂ = 0 from orthogonal g (n:=0) (k:=1) (by decide),
    norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hw
  have hb := scalar_bound hv hw (h₃ β hm r hr) (h₄ β hm r hr)
  have hg := Pair.Sample.signal_gap hu (show |(0:ℝ)| ≤ a by rw [abs_zero];exact w.pos.le)
  rw [sub_zero,show signal 0 = 0 by simp [signal],sub_zero] at hg
  have hg' : δ / C ≤ |signal t| := (div_le_iff₀ hc).mpr (by
    rw [mul_comm]
    exact ht.trans hg)
  have hq : δ/(4 * Real.cosh a^2) + 4*e = (δ/C)/2 := by
    change δ/(4*C)+4*(δ/(16*C)) = _
    ring
  linarith only [hq,hg',hb]

#print axioms no_scalar

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
