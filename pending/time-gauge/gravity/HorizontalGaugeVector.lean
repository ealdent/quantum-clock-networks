import HorizontalGaugePolynomial
import HorizontalGaugeMeasure

/-! # The weak operator test on a single nonzero vector

There is no assumption here about an operator domain for products.
The possible vector D in the theorem would be [H,A]ψ, or any vector
representing this pairing. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
abbrev State (μ : Measure Ω) := Lp ℂ 2 μ

def ActsOn (x y : State μ) (g : Ω → ℝ) : Prop :=
  ∀ᵐ z ∂μ, y z = (g z:ℂ) * x z

def overlap (D x : State μ) (z : Ω) := (⟪D z,x z⟫_ℂ).re

theorem overlap_integrable (D x : State μ) : Integrable (overlap D x) μ :=
  (L2.integrable_inner (𝕜:=ℂ) D x).re

theorem overlap_self (x : State μ) : overlap x x = fun z => ‖x z‖^2 :=
  funext fun z => inner_self_eq_norm_sq (𝕜:=ℂ) (x z)

theorem overlap_nonzero (x : State μ) (hx : x ≠ 0) : ¬ overlap x x =ᵐ[μ] 0 := by
  intro h
  apply hx
  rw [Lp.eq_zero_iff_ae_eq_zero]
  rw [overlap_self] at h
  filter_upwards [h] with z hz
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

theorem ActsOn.equals {x y : State μ} {g : Ω → ℝ} (h : ActsOn x y g)
    (D : State μ) :
    Integrable (fun z => g z * overlap D x z) μ ∧
    (∫ z, g z * overlap D x z ∂μ) = (⟪D,y⟫_ℂ).re := by
  have he : (fun z => g z * overlap D x z) =ᵐ[μ] overlap D y := by
    filter_upwards [h] with z hz
    rw [overlap,overlap,hz,← smul_eq_mul (↑(g z) : ℂ) (x z),inner_smul_right]
    simp
  refine ⟨(overlap_integrable D y).congr he.symm,?_⟩
  rw [integral_congr_ae he,L2.inner_def]
  exact integral_re (L2.integrable_inner (𝕜:=ℂ) D y)

namespace Observations
variable (d : Observations μ)

def CompactAt (K : ℝ) (x : State μ) : Prop :=
  ∀ k, ∀ᵐ z ∂μ, x z = 0 ∨
    ((∀ y, |d.low k z y| ≤ K) ∧ (∀ y, |d.high k z y| ≤ K))

def mark (k : ℕ) (P : Formula) (z : Ω) :=
  P.eval d.x (d.low k z) (d.high k z)

def trial (k : ℕ) (P : Formula) (z : Ω) :=
  (1+d.low k z d.x^2) * d.mark k P z - 1

def force (k : ℕ) (P : Formula) (z : Ω) :=
  3 * d.low k z d.x * d.mark k P z

/-- The right side is the actual numerical coefficient of the
double commutator of the ADM polynomial waves. -/
theorem no_vector {x : State μ} (hx : x ≠ 0) {K : ℝ} (hk : d.CompactAt K x) (D : State μ) :
    ¬ ∀ k P, ∃ y t : State μ, ActsOn x y (d.trial k P) ∧ ActsOn x t (d.force k P) ∧
      -2 * (⟪D,y⟫_ℂ).re = (⟪x,t⟫_ℂ).re := by
  intro he
  let w := fun z => -2 * overlap D x z
  have h0 : 0 ≤ᵐ[μ] overlap x x := by
    rw [overlap_self]
    exact Eventually.of_forall fun _ => sq_nonneg _
  have hb : d.Bounded K w (overlap x x) := by
    intro k
    filter_upwards [hk k] with z hz
    rcases hz with hz|hz
    · exact Or.inl (by simp [w,overlap,hz])
    exact Or.inr hz
  apply d.no_polynomials ((overlap_integrable D x).const_mul (-2))
    (overlap_integrable x x) h0 (overlap_nonzero x hx) hb
  intro k P
  obtain ⟨y,t,hy,ht,h⟩ := he k P
  have e1 := hy.equals D
  have e2 := ht.equals x
  change (∫ z, d.trial k P z * (-2 * overlap D x z) -
    d.force k P z * overlap x x z ∂μ) = 0
  simp_rw [mul_left_comm (d.trial k P _) (-2:ℝ)]
  rw [integral_sub (e1.1.const_mul _) e2.1,integral_const_mul,e1.2,e2.2,h,sub_self]

/-- On bounded smooth cylinders there is no support or geometric
moment requirement. σ may be the positive derivative of a bounded
function of the original integrated entry. -/
theorem no_bounded {x : State μ} (hx : x ≠ 0) (D : State μ) {σ : Ω → ℝ}
    (hs : Measurable σ) (hp : ∀ᵐ z ∂μ, 0 < σ z ∧ σ z ≤ 1) :
    ¬ ∀ j k, ∃ y t : State μ, ActsOn x y
      (fun z => clip (d.low k z d.x) - d.atLevel j k z) ∧
      ActsOn x t (fun z => σ z * gain (d.low k z d.x)) ∧
      (⟪D,y⟫_ℂ).re = (⟪x,t⟫_ℂ).re := by
  intro he
  let p := fun z => σ z * overlap x x z
  have hi : Integrable p μ := (overlap_integrable x x).bdd_mul' hs.aestronglyMeasurable
    (c:=1) (by filter_upwards [hp] with z hz; rw [Real.norm_eq_abs,abs_of_pos hz.1]; exact hz.2)
  have h0 : 0 ≤ᵐ[μ] p := by
    filter_upwards [hp] with z hz
    simp only [p,overlap_self]
    exact mul_nonneg hz.1.le (sq_nonneg _)
  have hn : ¬ p =ᵐ[μ] 0 := by
    intro h
    apply overlap_nonzero x hx
    filter_upwards [h,hp] with z hz h'
    exact (mul_eq_zero.mp hz).resolve_left h'.1.ne'
  apply d.no_cylinders (overlap_integrable D x) hi h0 hn
  intro j k
  obtain ⟨y,t,hy,ht,h⟩ := he j k
  have e1 := hy.equals D
  have e2 := ht.equals x
  simp only [p,mul_left_comm (gain _) (σ _),← mul_assoc (σ _)]
  rw [integral_sub e1.1 e2.1,e1.2,e2.2,h,sub_self]

end Observations
#print axioms ActsOn.equals
#print axioms Observations.no_vector
#print axioms Observations.no_bounded
end Kinetic
end ADM.MovingGauge.Horizontal
