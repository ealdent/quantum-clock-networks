import HorizontalGaugeLaws
import HorizontalGaugeCarrier

/-! # Incompatibility with the weak kinetic rule on one state

No support cutoff, finite moment, differentiability of a random
configuration, or regularity of a wavefunction is assumed. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {w p f g : Ω → ℝ} {R : Tests Ω} {M N : ℝ}
variable {U b : Ω → Data} {Y a : Ω → ℝ} {r : ℕ} {x v : V}

def speed (t y a : ℝ) := factor t y * (-a/4)

def Reads (r : ℕ) (x v : V) (U b : Data) (Y : ℝ) : Prop :=
  Mixed Y (Carrier.strength (b x)) (fun n => tape r U n x v)
    (fun n => tape r b n x v)

theorem speed_le {t y a : ℝ} (ht : 0 < t) (ha : 0 < a ∧ a ≤ 1) :
    |speed t y a| ≤ 1 := by
  rw [speed,abs_mul,abs_div,abs_neg,abs_of_pos ha.1]
  have h := ha.1
  exact mul_le_one₀ (factor_bound ht _) (by positivity) (by norm_num; linarith [ha.2])

theorem predicted (hh : Carrier R U b)
    (ht : ∀ᵐ z ∂μ, Reads r x v (U z) (b z) (Y z))
    (hw : Integrable w μ) (hp : Integrable p μ)
    (hid : ∀ {f g}, R.ok f g → Equation μ w p f g) (n : ℕ) :
    Equation μ w p (fun z => mark (decay n) (Y z)) 0 := by
  apply Equation.limit (M:=1+1/decay n) (N:=0) hw hp (fun j =>
    (hh.marked r x v j n).equation (fun _ => mark_bound (decay_pos n) _) hw hp hid)
  · exact fun _ _ => mark_bound (decay_pos n) _
  · simp
  · filter_upwards [ht] with z hz
    exact ((mark_continuous (decay_pos n)).tendsto _).comp (Mixed.limit hz)
  · exact Eventually.of_forall fun _ => tendsto_const_nhds

theorem no_equation (hh : Carrier R U b)
    (ht : ∀ᵐ z ∂μ, Reads r x v (U z) (b z) (Y z))
    (ha : ∀ z, 0 < a z ∧ a z ≤ 1)
    (hm : ∀ n, R.ok (fun z => mark (decay n) (Y z)) (fun z => speed (decay n) (Y z) (a z)))
    (hw : Integrable w μ) (hp : Integrable p μ)
    (hp0 : 0 ≤ᵐ[μ] p) (hn : ¬ p =ᵐ[μ] 0) :
    ¬ ∀ {f g}, R.ok f g → Equation μ w p f g := by
  intro hid
  have hz (n : ℕ) : Equation μ w p 0 (fun z => speed (decay n) (Y z) (a z)) := by
    have h1 := predicted hh ht hw hp hid n
    have h2 := hid (hm n)
    refine ⟨aestronglyMeasurable_const,h2.rate,?_⟩
    rw [← h2.eq,h1.eq]
    simp
  have hh' : Equation μ w p 0 (fun z => -a z/4) := by
    apply Equation.limit (M:=0) (N:=1) hw hp hz
    · simp
    · exact fun n z => speed_le (decay_pos n) (ha z)
    · exact Eventually.of_forall fun _ => tendsto_const_nhds
    · exact Eventually.of_forall fun z => by
        simpa only [speed,one_mul] using (factor_limit (Y z)).mul_const (-a z/4)
  have hi : Integrable (fun z => -a z/4 * p z) μ :=
    hp.bdd_mul' hh'.rate (c:=1) (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (ha z).1]
      norm_num
      linarith [(ha z).2])
  apply Observations.detect hn hi.neg
  · filter_upwards [hp0] with z h
    change 0 ≤ p z at h
    have ht' := (ha z).1
    change 0 ≤ -(-a z/4*p z) ∧ (-(-a z/4*p z) = 0 → p z = 0)
    rw [neg_div,neg_mul,neg_neg]
    exact ⟨by positivity,fun e => (mul_eq_zero.mp e).resolve_left (by positivity)⟩
  simp only [Pi.neg_apply]
  rw [integral_neg,← hh'.eq]
  simp

#print axioms predicted
#print axioms no_equation
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal
