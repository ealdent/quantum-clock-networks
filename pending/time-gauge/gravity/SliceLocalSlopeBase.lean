import SliceLocalWeightBase
import SliceLocalBlindEffect

/-! # Binary generator pairs depending on the whole first jet -/
noncomputable section
namespace ADM.Slice.Local.Slope
open Pair Filter
open LocalWeight (Dom Fixed oneGen pulseGen one_congr)
open Sample.Binary (weights site probe inclined inclined_jet inclined_good inclined_origin
  response pulse_slope coord)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : Bool → Frame} {i₀ : Bool} {R A : Surface} {h : ℝ} {Q B : Jet → Op E}
  {k : Fin 3} {K L : Module.End ℂ (Dom F i₀ E)}
  {m : V →L[ℝ] ℝ} {v : E} {Φ Ψ : Dom F i₀ E}

/-- The two generator actions on a common invariant domain. The coefficient
and the zeroth-order term are evaluated at the current first jet. -/
structure Acts (F : Bool → Frame) (i₀ : Bool) (h : ℝ) (Q B : Jet → Op E)
    (k : Fin 3) (K L : Module.End ℂ (Dom F i₀ E)) : Prop where
  unit : ∀ Ψ A, Good (Multi.chart F i₀) site A →
    (K Ψ).val A = (oneGen F i₀ (weights (Q (jet A 0))) h Ψ).val A + B (jet A 0) (Ψ.val A)
  pulse : ∀ Ψ A, Good (Multi.chart F i₀) site A →
    (L Ψ).val A = (pulseGen F i₀ (weights (Q (jet A 0))) h k Ψ).val A +
      (2:ℂ) • B (jet A 0) (Ψ.val A)

abbrev centered (F : Bool → Frame) (i₀ : Bool) (A : Surface) (m : V →L[ℝ] ℝ)
    (v : E) : Dom F i₀ E :=
  probe (Multi.chart F i₀) A (S:=site) (x:=0) (by simp [site]) m v

/-- Test the proposed bracket only on centered coordinates. An additional
zeroth-order correction on its right-hand side vanishes on these inputs. -/
def Exact (F : Bool → Frame) (i₀ : Bool) (h : ℝ) (Q : Jet → Op E)
    (k : Fin 3) (K L : Module.End ℂ (Dom F i₀ E)) : Prop :=
  ∀ A, Good (Multi.chart F i₀) site A → ∀ (m : V →L[ℝ] ℝ) (v : E),
    let Φ := centered F i₀ A m v
    ((K*L - L*K) Φ).val A =
      (Multi.raised F i₀ (weights (Q (jet A 0))) h (regular_one site) (regular_zero site)
        (regular_pulse site (k,false)) (regular_zero site) Φ).val A

/-- Only first-order flatness in directions fixing the marked event is needed. -/
def Still (Φ : Dom F i₀ E) (R : Surface) : Prop :=
  ∀ d : Surface, Regular site V d → d 0 = 0 → vary Φ.val R d = 0

theorem Still.pulse (ha : Still Φ R) (hg : Good (Multi.chart F i₀) site R)
    (p : Bool → Op E) (h : ℝ) (k : Fin 3) :
    (pulseGen F i₀ p h k Φ).val R = (2:ℂ) • (oneGen F i₀ p h Φ).val R := by
  simp only [pulseGen,oneGen,Multi.gen_apply,Submodule.coe_sum,Finset.sum_apply,
    Sample.post_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_smul]
  apply congrArg (p i)
  let d := deform (F i) (Symbol.pulse (k,false)) 0 R
  let e := deform (F i) 1 0 R
  have hd : Regular site V d :=
    (Multi.point F i₀ i (regular_pulse site (k,false)) (regular_zero site)).regular hg
  have he : Regular site V e :=
    (Multi.point F i₀ i (regular_one site) (regular_zero site)).regular hg
  have hc : Regular site V ((1:ℝ) • d + (-2:ℝ) • e) := by
    intro x hx
    filter_upwards [hd x hx,he x hx] with y hy hz
    exact (hy.const_smul (1:ℝ)).add (hz.const_smul (-2:ℝ))
  have hv := ha _ hc (by simp [d,e,deform,Symbol.pulse])
  have hf : Test (Multi.chart F i₀) site Φ.val := Φ.property
  rw [hf.linear hg hd he 1 (-2),one_smul,neg_smul,← sub_eq_add_neg,sub_eq_zero] at hv
  change (-Complex.I * (h:ℂ)) •
      delta (Multi.chart F i₀) site (deform (F i) (Symbol.pulse (k,false)) 0) Φ.val R =
    (2:ℂ) • (-Complex.I * (h:ℂ)) • delta (Multi.chart F i₀) site (deform (F i) 1 0) Φ.val R
  rw [delta_at hg,delta_at hg]
  change (-Complex.I * (h:ℂ)) • vary Φ.val R d =
    (2:ℂ) • (-Complex.I * (h:ℂ)) • vary Φ.val R e
  rw [hv,smul_comm]
  simp only [two_smul]

theorem Acts.on_event (ha : Acts F i₀ h Q B k K L)
    (hg : Good (Multi.chart F i₀) site R) (hp : Fixed Φ R) :
    (L Φ).val R = (2:ℂ) • (K Φ).val R := by
  rw [ha.pulse Φ R hg,hp.pulse hg,ha.unit Φ R hg,smul_add]

#print axioms Still.pulse
#print axioms Acts.on_event
end ADM.Slice.Local.Slope
