import GraphKinematicsTransport

/-! # From a Gaussian lift of each generating gradient to actual kinetic operators -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

namespace Gaussian
open MeasureTheory MovingGauge
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [Nontrivial E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {γ : Measure E} [IsProbabilityMeasure γ] {j : H →L[ℝ] E}
    {J B C X : ℝ}

variable {D : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {p : Patch D γ} {q : Tensor D} {a : D}

def Lift.cost (l : Lift p q a j) (J : ℝ) (w : D) :=
  2*l.charge J*‖p.c.read w‖ + ‖p.c.read (q.G a w) p.c.start‖

/-- All assumptions are on the Gaussian correction and on scalar observables.
There is no bound on a divergence, a likelihood derivative or a form in the
physical Hilbert norm among the hypotheses. -/
structure Atlas (s : Positions D Y) (q : Tensor D) (γ : Measure E)
    [IsProbabilityMeasure γ] (j : H →L[ℝ] E) (J : ℝ) where
  series : Series γ j J
  norm : ‖j‖ ≤ 1
  nonneg : 0 ≤ J
  patch : ℕ → Patch D γ
  mix : s.Mixture (fun n => (patch n).c)
  generators : Set D
  generates : Algebra.adjoin ℂ generators = ⊤
  lift : ∀ a ∈ generators, ∀ n, Lift (patch n) q a j
  finite : ∀ a ha w, Summable (fun n => (lift a ha n).cost J w ^ 2)

namespace Atlas
variable {s : Positions D Y} (u : Atlas s q γ j J)
include u

theorem score (a : D) : s.Score q a := by
  apply s.generated q u.generates _ a
  intro r hr
  choose path hrate using fun n => (u.lift r hr n).speed u.series u.norm u.nonneg
  apply s.score q u.mix path
  intro w
  simpa only [Chart.Speed.cost,hrate,Lift.cost] using u.finite r hr w

theorem realize [CompleteSpace Y] (W : s.Potential) :
    ∃! T : s.Operator, s.Develops q W T :=
  s.construct q W u.generates (fun a _ => u.score a)

theorem products [CompleteSpace Y] {W : s.Potential} {T : s.Operator}
    (h : s.Develops q W T) (r l b : D) :
    ∃ x y z : Y, s.Product r (T (s.insertion (l*b))) x ∧
      s.Product l (T (s.insertion (r*b))) y ∧
      s.Product (r*l) (T (s.insertion b)) z ∧
      T (s.insertion (r*(l*b))) - x - y + z = (-2:ℂ) • s.J (q.G r l*b) :=
  s.all_products q W u.generates (fun a _ => u.score a) h r l b

omit u in
theorem pointwise {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Positions D (Lp ℂ 2 μ)} (u : Atlas s q γ j J)
    (f : D → Ω → ℂ) (hm : ∀ p b : D, ∀ᵐ z ∂μ, s.J (p*b) z = f p z*s.J b z)
    (hd : ∀ p, s.Total p) {W : s.Potential} {T : s.Operator}
    (h : s.Develops q W T) (r l b : D) :
    ∀ᵐ z ∂μ,
      T (s.insertion (r*(l*b))) z - f r z * T (s.insertion (l*b)) z -
        f l z * T (s.insertion (r*b)) z + f r z * f l z * T (s.insertion b) z =
        (-2:ℂ)*s.J (q.G r l*b) z := by
  obtain ⟨x,y,v,hx,hy,hv,he⟩ := u.products h r l b
  obtain ⟨u',hu'⟩ := s.slot q W h (u.score (star b)) l
  have hv' : s.Product r u' v := by
    intro a
    rw [hv,hu',star_mul,mul_assoc]
  let A := T (s.insertion (r*(l*b)))
  have hval : ∀ᵐ z ∂μ, A z - x z - y z + v z = (-2:ℂ)*s.J (q.G r l*b) z := by
    filter_upwards [Lp.coeFn_sub A x,Lp.coeFn_sub (A-x) y,Lp.coeFn_add (A-x-y) v,
      Lp.coeFn_smul (-2:ℂ) (s.J (q.G r l*b))] with z h₁ h₂ h₃ h₄
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h₁ h₂ h₃ h₄
    rw [← h₁,← h₂,← h₃,show A-x-y+v = _ from he,h₄]
  filter_upwards [hval,s.pointwise (hm r) (hd r) hx,s.pointwise (hm l) (hd l) hy,
    s.pointwise (hm l) (hd l) hu',s.pointwise (hm r) (hd r) hv'] with z ht h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₄,h₃,←mul_assoc (f r z) (f l z)] at ht
  exact ht

end Atlas
end Gaussian
#print axioms Gaussian.Atlas.score
#print axioms Gaussian.Atlas.realize
#print axioms Gaussian.Atlas.pointwise
end ADM.GraphKinematics
