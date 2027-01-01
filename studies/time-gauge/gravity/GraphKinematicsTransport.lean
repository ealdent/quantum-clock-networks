import GraphKinematicsPatch

/-! # Lifting individual local position gradients to ambient Gaussian charts -/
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

/-- A lift specifies the ordinary scalar velocities of position tests and
an estimate on a map in the ambient Hilbert chart. It contains no score,
unitary, density derivative or Hamiltonian. -/
structure Lift (p : Patch D γ) (q : Tensor D) (a : D) (j : H →L[ℝ] E) where
  K : ℝ → E → H
  C : ℝ
  nonneg : 0 ≤ C
  small : ∀ᶠ t : ℝ in 𝓝 0, Small Set.univ (K t) (C*|t|) (C*|t|)
  test : ∀ b z, p.χ z ≠ 0 →
    HasDerivAt (fun t => p.F b (z+j (K t z))) (p.F (q.G a b) z) 0
  bound : ∀ b, ∃ M : ℝ, ∀ᶠ t : ℝ in 𝓝 0, ∀ z, p.χ z ≠ 0 →
    ‖p.F b (z+j (K t z))-p.F b z‖ ≤ M*|t|

namespace Lift
variable {p : Patch D γ} {q : Tensor D} {a : D}

def charge (l : Lift p q a j) (J : ℝ) := constant J p.X * l.C

private theorem basis (g : Series γ j J) (hj : ‖j‖ ≤ 1) (hJ : 0 ≤ J)
    (l : Lift p q a j) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ y : Lp ℂ 2 γ, ‖y-p.c.start‖ ≤ l.charge J * |t| ∧
    ∀ b, ⟪y,p.c.read b y⟫_ℂ = ∫ z, p.raw b (fun x => x + j (l.K t x)) z ∂γ := by
  have ht : Tendsto (fun t : ℝ => (l.C*|t|)^2) (𝓝 0) (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x:=l.C) (f:=𝓝 (0:ℝ))).mul tendsto_id.abs).pow 2)
  have hu : Tendsto (fun t : ℝ => (l.C*|t|)^2*J) (𝓝 0) (𝓝 0) := by
    simpa using ht.mul_const J
  have h : (0:ℝ) < 1/2 := by norm_num
  filter_upwards [l.small,ht.eventually (eventually_le_nhds h),
    hu.eventually (eventually_le_nhds h)] with t hs h₁ h₂
  obtain ⟨y,hv,hw⟩ := weighted g hj hJ hs h₁ h₂ p.measurable p.nonneg
    p.bounded p.lip p.init
  exact ⟨y,by rw [charge,mul_assoc]; exact hv,
    fun b => hw (p.F b) (p.meas b) _ (p.acts b y)⟩

theorem speed (g : Series γ j J) (hj : ‖j‖ ≤ 1) (hJ : 0 ≤ J)
    (l : Lift p q a j) : ∃ d : p.c.Speed q a, d.rate = l.charge J := by
  classical
  let good (t : ℝ) (y : Lp ℂ 2 γ) := ‖y-p.c.start‖ ≤ l.charge J * |t| ∧
    ∀ b, ⟪y,p.c.read b y⟫_ℂ = ∫ z, p.raw b (fun x => x + j (l.K t x)) z ∂γ
  let y (t : ℝ) := if h : ∃ v, good t v then h.choose else p.c.start
  have ok : ∀ᶠ t in 𝓝 (0:ℝ), good t (y t) := by
    filter_upwards [l.basis g hj hJ] with t ht
    change ∃ v, good t v at ht
    rw [show y t = ht.choose from dif_pos ht]
    exact ht.choose_spec
  have hz : y 0 = p.c.start := by
    have h := ok.self_of_nhds.1
    rw [abs_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  have hC : 0 ≤ l.charge J :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) p.nonneg) l.nonneg
  refine ⟨⟨y,hz,l.charge J,hC,ok.mono fun _ h => h.1,?_⟩,rfl⟩
  intro b
  let T (t : ℝ) (z : E) := z+j (l.K t z)
  have h₀ (z : E) : T 0 z = z := by
    have he := l.small.self_of_nhds.bound z trivial
    rw [abs_zero,mul_zero] at he
    simp only [T,norm_le_zero_iff.mp he,map_zero,add_zero]
  have hm : ∀ᶠ t in 𝓝 (0:ℝ), Measurable (T t) :=
    l.small.mono fun _ ht => measurable_id.add (j.measurable.comp ht.measurable)
  exact (p.variation h₀ hm b (q.G a b) (l.test b) (l.bound b)).congr_of_eventuallyEq
    (ok.mono fun _ h => h.2 b)

end Lift
end Gaussian
#print axioms Gaussian.Lift.speed
end ADM.GraphKinematics
