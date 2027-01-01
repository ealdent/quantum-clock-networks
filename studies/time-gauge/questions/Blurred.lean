import Linked
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- A number such as the volume of space, read with a small blur. The state of the universe is a function `Ψ` of this number `v`, with values in the states of the rest. The clock at the reading `r` is in
   the state `g (v - r)`, where `g` is a wave packet that is zero outside of `[-w, w]`. -/
namespace Blurred
open Overlap Set
open scoped ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- A wave packet. -/
structure Packet (g : ℝ → ℂ) (w : ℝ) : Prop where
  w0 : 0 < w
  cont : Continuous g
  some : ∃ s ∈ Icc (-w) w, g s ≠ 0

variable {g : ℝ → ℂ} {w : ℝ}

/-- How much the readings `r` and `r'` overlap. -/
noncomputable def ov (g : ℝ → ℂ) (w r r' : ℝ) : ℂ := ∫ s in (-w)..w, conj (g s) * g (r + s - r')

theorem ov_self (p : Packet g w) (r : ℝ) : ov g w r r ≠ 0 := by
  have w0 := p.w0
  have cont := p.cont
  obtain ⟨s, hs, gs⟩ := p.some
  have pos : 0 < ∫ s in (-w)..w, ‖g s‖ ^ 2 := intervalIntegral.integral_pos (by linarith) (by fun_prop) (fun _ _ => by positivity) ⟨s, hs, by positivity⟩
  have e : ov g w r r = ((∫ s in (-w)..w, ‖g s‖ ^ 2 : ℝ) : ℂ) := by
    unfold ov
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [add_sub_cancel_left]
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [e]; exact_mod_cast pos.ne'

/-- The clock that reads `v` with the blur `g`. -/
noncomputable def dial (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] (p : Packet g w) : Dial ℂ ℝ C(ℝ, H) H where
  put r := { toFun := fun u => ⟨fun v => g (v - r) • u, by have := p.cont; fun_prop⟩
             map_add' := fun u v => by ext s; simp
             map_smul' := fun a u => by ext s; simp [smul_comm a] }
  get r := { toFun := fun Ψ => ∫ s in (-w)..w, conj (g s) • Ψ (r + s)
             map_add' := fun Ψ Φ => by
               have := p.cont
               simp only [ContinuousMap.add_apply, smul_add]
               exact intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
             map_smul' := fun a Ψ => by
               simp only [ContinuousMap.smul_apply, RingHom.id_apply]
               rw [← intervalIntegral.integral_smul]
               exact intervalIntegral.integral_congr fun s _ => smul_comm _ _ _ }
  ov r r' := ov g w r r'
  meet r r' u := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, smul_smul]
    exact intervalIntegral.integral_smul_const _ _
  real := ov_self p

theorem linked (p : Packet g w) (r r' : ℝ) : (dial H p).Linked r r' := by
  have := p.cont
  refine Linked.all_linked _ (fun r => ?_) (fun r' => ?_) r r'
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun r' s => conj (g s) * g (r + s - r')) (by fun_prop) _ _
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun r s => conj (g s) * g (r + s - r')) (by fun_prop) _ _

/-- **However small the blur, there is one history.** A change of description that keeps the blurred readings does the same to the rest at every reading. -/
theorem one_history (p : Packet g w) {W : C(ℝ, H) →ₗ[ℂ] C(ℝ, H)} (h : (dial H p).Keeps W) : ∃ U : H →ₗ[ℂ] H, ∀ r Ψ, (dial H p).get r (W Ψ) = U ((dial H p).get r Ψ) := by
  obtain ⟨U, -, k⟩ := one_frame h (linked p)
  exact ⟨U, k⟩

omit [CompleteSpace H] in
/-- **Without any blur there is none.** Every reversible change of the states of the rest that depends on `v` without jumps keeps the value of `Ψ` at every `v` apart from all others. For instance, a history that
    obeys a law `T v` turns into one that does not change at all. -/
theorem sharp (T T' : ℝ → H →L[ℂ] H) (cT : Continuous T) (undo : ∀ v u, T' v (T v u) = u) (cT' : Continuous T') (u : H) :
    ∃ W : C(ℝ, H) →ₗ[ℂ] C(ℝ, H), (∀ v Ψ, W Ψ v = T' v (Ψ v)) ∧ ∀ v, W ⟨fun v => T v u, by fun_prop⟩ v = u :=
  ⟨{ toFun := fun Ψ => ⟨fun v => T' v (Ψ v), by fun_prop⟩, map_add' := fun Ψ Φ => by ext v; simp, map_smul' := fun a Ψ => by ext v; simp }, fun v Ψ => rfl, fun v => undo v u⟩

#print axioms ov_self
#print axioms linked
#print axioms one_history
#print axioms sharp
end Blurred
