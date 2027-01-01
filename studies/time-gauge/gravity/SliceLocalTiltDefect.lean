import SliceLocalTiltDerivative

/-! # Exact moving-weight defect after summing the two histories -/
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
open scoped InnerProductSpace
variable {z : Jet} {f g : Frame}

theorem Acts.pulse_correction (ha : Acts F i₀ h Q B k K L)
    (hg : Good (Multi.chart F i₀) site R)
    (hq : DifferentiableAt ℝ (fun w => Q w v) (jet R 0)) (m : V →L[ℝ] ℝ) :
    let p := weights (Q (jet R 0))
    let Φ := centered F i₀ R m v
    let Ψ := K Φ - oneGen F i₀ p h Φ
    let α := m ((F false).n (jet R 0)) - m ((F true).n (jet R 0))
    (pulseGen F i₀ p h k Ψ).val R - (2:ℂ) • (oneGen F i₀ p h Ψ).val R =
      -((h:ℂ)^2 • ((α:ℂ) • tilted F Q (jet R 0) (coord k) v)) := by
  intro p Φ Ψ α
  simp only [pulseGen,oneGen,Multi.gen_apply,Submodule.coe_sum,Finset.sum_apply,
    Sample.post_apply,Finset.smul_sum,← Finset.sum_sub_distrib]
  trans ∑ i : Bool, p i (-((h:ℂ)^2 • ((α:ℂ) • velocity Q (F i) (jet R 0) (coord k) v)))
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul,← map_sub]
    exact congrArg (p i) (ha.advance_branch hg hq m i)
  · simp only [Fintype.sum_bool,p,weights,tilted,map_neg,map_smul]
    module

private theorem double_unit (hg : Good (Multi.chart F i₀) site R) (p : Bool → Op E) (h : ℝ)
    (he : ∀ A, Good (Multi.chart F i₀) site A → Φ.val A = (2:ℂ) • Ψ.val A) :
    (oneGen F i₀ p h Φ).val R = (2:ℂ) • (oneGen F i₀ p h Ψ).val R := by
  rw [one_congr (Φ:=Φ) (Ψ:=(2:ℂ) • Ψ) hg p h he,map_smul]
  rfl

theorem Acts.correction (ha : Acts F i₀ h Q B k K L)
    (hg : Good (Multi.chart F i₀) site R)
    (hq : DifferentiableAt ℝ (fun w => Q w v) (jet R 0)) (m : V →L[ℝ] ℝ) :
    let p := weights (Q (jet R 0))
    let Φ := centered F i₀ R m v
    let J := oneGen F i₀ p h
    let M := pulseGen F i₀ p h k
    let α := m ((F false).n (jet R 0)) - m ((F true).n (jet R 0))
    ((K*L-L*K) Φ).val R - ((J*M-M*J) Φ).val R =
      (h:ℂ)^2 • ((α:ℂ) • tilted F Q (jet R 0) (coord k) v) := by
  intro p Φ J M α
  have hp : ∀ A, Fixed Φ A := centered_fixed F i₀ R m v
  have h₁ : ∀ A, Good (Multi.chart F i₀) site A → (L Φ).val A = (2:ℂ) • (K Φ).val A :=
    fun A hA => ha.on_event hA (hp A)
  have h₂ : ∀ A, Good (Multi.chart F i₀) site A → (M Φ).val A = (2:ℂ) • (J Φ).val A :=
    fun A hA => (hp A).pulse hA p h k
  have h₃ : (M (K Φ - J Φ)).val R - (2:ℂ) • (J (K Φ - J Φ)).val R =
      -((h:ℂ)^2 • ((α:ℂ) • tilted F Q (jet R 0) (coord k) v)) := ha.pulse_correction hg hq m
  simp only [map_sub,Submodule.coe_sub,Pi.sub_apply,smul_sub] at h₃
  have he₁ : (J (L Φ)).val R = (2:ℂ) • (J (K Φ)).val R := double_unit hg p h h₁
  have he₂ : (J (M Φ)).val R = (2:ℂ) • (J (J Φ)).val R := double_unit hg p h h₂
  simp only [LinearMap.sub_apply,Submodule.coe_sub,Pi.sub_apply,Module.End.mul_apply]
  rw [ha.unit (L Φ) R hg,ha.pulse (K Φ) R hg,h₁ R hg,map_smul,add_sub_add_right_eq_sub]
  change (J (L Φ)).val R - (M (K Φ)).val R - ((J (M Φ)).val R - (M (J Φ)).val R) = _
  rw [he₁,he₂,← neg_eq_iff_eq_neg.mpr h₃]
  abel

/-- Once the weight is idempotent at the current jet the entire residual
is this tilt term, with positive squared Planck scale. -/
theorem Acts.tilt_defect (ha : Acts F i₀ h Q B k K L)
    (hg : Good (Multi.chart F i₀) site R) (hh : h ≠ 0)
    (hn : (F false).n (jet R 0) ≠ (F true).n (jet R 0))
    (hp : Q (jet R 0) * Q (jet R 0) = Q (jet R 0)) (m : V →L[ℝ] ℝ) (v : E) :
    let p := weights (Q (jet R 0))
    let Φ := centered F i₀ R m v
    let α := m ((F false).n (jet R 0)) - m ((F true).n (jet R 0))
    ((K*L-L*K) Φ).val R - (Multi.raised F i₀ p h (regular_one site)
      (regular_zero site) (regular_pulse site (k,false)) (regular_zero site) Φ).val R =
       (h:ℂ)^2 • ((α:ℂ) • tilted F Q (jet R 0) (coord k) v) := by
  have hq := (ha.smooth_weight (hg.mem (x:=0) (by simp [site])) (.inr hn) hh v).differentiableAt
    (by simp)
  have hc := ha.correction hg hq m
  have ht := Multi.anomaly_probe F i₀ h (Q (jet R 0)) hg (x:=0) (by simp [site])
    (regular_pulse site (k,false)) m v
  rw [Multi.anomaly,LinearMap.sub_apply,Submodule.coe_sub,Pi.sub_apply,hp,
    sub_self,ContinuousLinearMap.zero_apply,smul_zero,smul_zero,neg_zero,sub_eq_zero] at ht
  dsimp only at hc ⊢
  rw [← ht]
  exact hc

#print axioms Acts.pulse_correction
#print axioms Acts.correction
#print axioms Acts.tilt_defect
end ADM.Slice.Local.Slope
