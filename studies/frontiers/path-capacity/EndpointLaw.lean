import Frontiers.path_capacity.extensions.PathEndpoints
import Frontiers.path_capacity.extensions.ExtraMoment

/-! All optimal priors agree on every continuous statistic of the
state. The quadrature may depend on the statistic. The **physical**
endpoint states are the same in all these quadratures. -/
namespace PathMoments.Source
open Real Matrix SignalInfo SignalRead MeasureTheory Finset PathCode PathQubit
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable (R : Source Interval 2) (μ : Measure Interval) [IsProbabilityMeasure μ]
  {L : ℝ} (h : R.budget L) (lo : 0 < L) (hi : L ≤ π/2)
  (e : R.information μ = pairInfo (cos L))

def event (A : Q) := {x | R.state x = A}

theorem event_meas (A : Q) : MeasurableSet (R.event A) :=
  (isClosed_eq R.regular continuous_const).measurableSet

include h lo hi e

theorem exact_stat (f : Q → ℝ) (c : Continuous (fun x => f (R.state x))) :
    (R.state start).det = 0 ∧ (R.state finish).det = 0 ∧
    turn (R.state start) (R.state finish) = L ∧
    (∫ x, f (R.state x) ∂μ) = (f (R.state start) + f (R.state finish))/2 := by
  obtain ⟨n,_,t,p,hp,ht,sp,_,_,l,k,m⟩ := R.more μ h c
  let P := R.sample t
  have d : P.chi hp = pairInfo (cos L) := k.trans e
  have u := ((classify P hp sp l lo hi).mp d).1
  have g := (whole P hp sp l lo hi d).2.1
  obtain ⟨a,b⟩ := R.pin h _ _ (ht.monotone (Fin.zero_le (Fin.last n))) lo g
  rw [← a,← b,← m.exact_sum]
  exact ⟨u 0,u _,g,Endpoints.halves P hp sp l lo hi d f⟩

theorem concentrated :
    ∀ᵐ t ∂μ, R.state t = R.state start ∨ R.state t = R.state finish := by
  let f := fun A => dist A (R.state start) * dist A (R.state finish)
  have a : Continuous (fun x => f (R.state x)) :=
    (R.regular.dist continuous_const).mul (R.regular.dist continuous_const)
  have w := (R.exact_stat μ h lo hi e f a).2.2.2
  have u : (∫ x, f (R.state x) ∂μ) = 0 := by simpa [f] using w
  have k := (integral_eq_zero_iff_of_nonneg
    (show 0 ≤ fun x => f (R.state x) from fun _ => mul_nonneg dist_nonneg dist_nonneg)
    (sum_exists μ a)).mp u
  filter_upwards [k] with t ht
  change f (R.state t) = 0 at ht
  simpa only [f,mul_eq_zero,dist_eq_zero] using ht

theorem fair_events :
    μ.real (R.event (R.state start)) = 1/2 ∧ μ.real (R.event (R.state finish)) = 1/2 := by
  have p := R.concentrated μ h lo hi e
  have k (A B : Q) (ne : A ≠ B) (v : (A = R.state start ∧ B = R.state finish) ∨
      (B = R.state start ∧ A = R.state finish)) : μ.real (R.event A) = 1/2 := by
    let f := fun C => dist C B / dist A B
    have a : Continuous (fun x => f (R.state x)) :=
      (R.regular.dist continuous_const).div_const _
    have r : f A = 1 := div_self (dist_ne_zero.mpr ne)
    have b : f B = 0 := by simp [f]
    have q := (R.exact_stat μ h lo hi e f a).2.2.2
    have g : (fun x => f (R.state x)) =ᵐ[μ] (R.event A).indicator (1 : Interval → ℝ) := by
      filter_upwards [p] with x hx
      have s : R.state x = A ∨ R.state x = B := by
        rcases v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hx
        exact hx.symm
      rcases s with w|w
      · rw [Set.indicator_of_mem (show x ∈ R.event A from w),w,r];rfl
      rw [Set.indicator_of_notMem (show x ∉ R.event A from fun z => ne (Eq.trans
        (show R.state x = A from z).symm w)),w,b]
    rw [integral_congr_ae g,integral_indicator_one (R.event_meas _)] at q
    rcases v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith
  have u := (R.exact_stat μ h lo hi e (fun _ => 0) continuous_const).2.2.1
  have ne : R.state start ≠ R.state finish := fun r => by
    rw [r,turn_self (R.ps _) (R.tr _)] at u;exact lo.ne u
  exact ⟨k _ _ ne (.inl ⟨rfl,rfl⟩),k _ _ ne.symm (.inr ⟨rfl,rfl⟩)⟩

end
end PathMoments.Source
