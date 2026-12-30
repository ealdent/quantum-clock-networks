import ModularTime.LateAlarm
import Mathlib.MeasureTheory.Function.L2Space
noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology

open scoped InnerProductSpace ComplexConjugate
open SpectrumTest

namespace Band

abbrev Space (ν : Measure ℝ) := Lp ℂ 2 ν

variable {ν : Measure ℝ} {f : ℝ → ℂ}

structure Bounded (ν : Measure ℝ) (f : ℝ → ℂ) : Prop where
  cont : Continuous f
  unit : ∀ᵐ x ∂ν, ‖f x‖ ≤ 1

theorem Bounded.mem (h : Bounded ν f) (v : Space ν) :
    MemLp (fun x => f x * v x) 2 ν := by
  refine (Lp.memLp v).norm.mono' (h.cont.aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable v)) ?_
  filter_upwards [h.unit] with x hx
  simp only [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hx

def Bounded.act (h : Bounded ν f) (v : Space ν) : Space ν := (h.mem v).toLp _

theorem Bounded.apply (h : Bounded ν f) (v : Space ν) :
    ∀ᵐ x ∂ν, h.act v x = f x * v x := (h.mem v).coeFn_toLp

def Bounded.linear (h : Bounded ν f) : Space ν →ₗ[ℂ] Space ν where
  toFun := h.act
  map_add' u v := by
    apply Lp.ext
    filter_upwards [h.apply u,h.apply v,h.apply (u+v),Lp.coeFn_add u v,
      Lp.coeFn_add (h.act u) (h.act v)] with x a b c d e
    simp only [c,e,Pi.add_apply,a,b,d,mul_add]
  map_smul' r u := by
    change _ = r • h.act u
    apply Lp.ext
    filter_upwards [h.apply u,h.apply (r • u),Lp.coeFn_smul r u,
      Lp.coeFn_smul r (h.act u)] with x a b c d
    simp only [b,c,d,Pi.smul_apply,a,smul_eq_mul,mul_left_comm]

theorem Bounded.norm (h : Bounded ν f) (v : Space ν) : ‖h.linear v‖ ≤ 1 * ‖v‖ := by
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h.apply v,h.unit] with x a b
  change ‖h.act v x‖ ≤ _
  rw [a,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) b

def Bounded.operator (h : Bounded ν f) : Space ν →L[ℂ] Space ν :=
  h.linear.mkContinuous 1 h.norm

def phase (t x : ℝ) := Complex.exp (↑(t*x) * Complex.I)

theorem unit (t x : ℝ) : ‖phase t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem ph_add (s t x : ℝ) : phase (s+t) x = phase s x * phase t x := by
  unfold phase
  rw [add_mul,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem ph_zero (x : ℝ) : phase 0 x = 1 := by simp [phase]

theorem bound (ν : Measure ℝ) (t : ℝ) : Bounded ν (phase t) :=
  ⟨by unfold phase; fun_prop,Eventually.of_forall fun x => (unit t x).le⟩

def rotate (ν : Measure ℝ) (t : ℝ) : Space ν →ₗ[ℂ] Space ν := (bound ν t).linear

theorem rotate_apply (t : ℝ) (v : Space ν) :
    ∀ᵐ x ∂ν, rotate ν t v x = phase t x * v x := (bound ν t).apply v

theorem law (s t : ℝ) (v : Space ν) :
    rotate ν s (rotate ν t v) = rotate ν (s+t) v := by
  apply Lp.ext
  filter_upwards [rotate_apply (s+t) v,rotate_apply t v,
    rotate_apply s (rotate ν t v)] with x a b c
  rw [c,a,b,ph_add,mul_assoc]

theorem origin (v : Space ν) : rotate ν 0 v = v := by
  apply Lp.ext
  filter_upwards [rotate_apply 0 v] with x a
  rw [a,ph_zero,one_mul]

def flow (ν : Measure ℝ) (t : ℝ) : Space ν ≃ₗᵢ[ℂ] Space ν where
  toLinearMap := rotate ν t
  invFun := rotate ν (-t)
  left_inv v := by change rotate ν _ (rotate ν _ v) = _; rw [law,neg_add_cancel,origin]
  right_inv v := by change rotate ν _ (rotate ν _ v) = _; rw [law,add_neg_cancel,origin]
  norm_map' v := by
    change ‖rotate ν t v‖ = _
    have a : ∀ᵐ x ∂ν, ‖rotate ν t v x‖ = ‖v x‖ := by
      filter_upwards [rotate_apply t v] with x hx
      rw [hx,norm_mul,unit,one_mul]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (a.mono fun _ h => h.le))
      (Lp.norm_le_norm_of_ae_le (a.mono fun _ h => h.ge))

theorem flow_apply (t : ℝ) (v : Space ν) :
    ∀ᵐ x ∂ν, flow ν t v x = phase t x * v x := rotate_apply t v

end Band
end ModularTime.Alarm

