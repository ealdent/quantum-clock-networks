import SliceReductionPhysical

/-! # Normalized weak averages on the angular circles -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Plane
open Pair Quantum MeasureTheory
open scoped InnerProduct Real
open TorusSpace (Point axis)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open AntiWick (turn)
open AntiWick.Infinite (neutral Space End component operator operator_inner operator_norm
  operator_selfAdjoint AllMode analyze law weak_integrable)
open AntiWick.Infinite.Packet (circle circle_continuous circle_bound turn_continuous)
variable {s c a h t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1800000

/-- Normalized integration in one angular coordinate. -/
def Arc (f : ℝ → ℂ) (z : ℂ) : Prop :=
  IntegrableOn f (Ioc 0 (2 * π)) ∧ z = (2*π)⁻¹ • ∫ t in Ioc 0 (2*π), f t

variable {f g : ℝ → ℂ} {v z : ℂ}

theorem Arc.sub (hf : Arc f v) (hg : Arc g z) :
    Arc (fun t => f t - g t) (v-z) := by
  refine ⟨hf.1.sub hg.1,?_⟩
  rw [hf.2,hg.2,integral_sub hf.1 hg.1,smul_sub]

/-- If the mean exceeds a threshold, a member on the same circle does too. -/
theorem Arc.pick (hf : Arc f z) {d : ℝ} (hd : d < ‖z‖) :
    ∃ t, d < ‖f t‖ := by
  by_contra! hn
  apply hd.not_ge
  rw [hf.2,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr Real.two_pi_pos),
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le,inv_mul_le_iff₀ Real.two_pi_pos]
  have hs := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=2*π) (f:=f) (C:=d) (fun t _ => hn t)
  simpa [abs_of_pos Real.pi_pos,mul_comm] using hs

/-- Weak operator integral. Every pair of vectors is allowed. -/
def Mean {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : ℝ → Op E) (A : Op E) : Prop :=
  ∀ u v, Arc (fun t => ⟪u,F t v⟫_ℂ) ⟪u,A v⟫_ℂ
#print axioms Arc.sub
#print axioms Arc.pick

end Plane

end ADM.Slice
