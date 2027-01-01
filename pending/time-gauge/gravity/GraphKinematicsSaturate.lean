import GraphKinematicsGaussian

/-! # Quasi-invariance from countable changes of charts

Each transformed *point* only needs to lie in one positive chart.
In particular a single correction need not map the whole cutoff to itself.
-/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

namespace Gaussian
open MeasureTheory MovingGauge
variable {E H Ω : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace Ω] {γ : Measure E}
    {j : H →L[ℝ] E} {J : ℝ}

/-- The weights of the countable mixture are included in the cutoffs. -/
structure Bank (E Ω : Type) [MeasurableSpace E] [MeasurableSpace Ω] where
  π : ℕ → E → Ω
  χ : ℕ → E → ℝ
  meas : ∀ n, Measurable (π n)
  measurable : ∀ n, Measurable (χ n)

namespace Bank
variable (b : Bank E Ω)

def law (γ : Measure E) :=
  Measure.sum (fun n => (γ.withDensity (fun z => ENNReal.ofReal (b.χ n z ^ 2))).map (b.π n))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem null {A : Set Ω} (hA : MeasurableSet A) :
    b.law γ A = 0 ↔ ∀ n, ∀ᵐ z ∂γ, b.χ n z ≠ 0 → b.π n z ∉ A := by
  have h : (∀ᵐ x ∂b.law γ, x ∉ A) ↔ b.law γ A = 0 := by simp [ae_iff]
  rw [←h,law,Measure.ae_sum_iff]
  apply forall_congr'
  intro n
  rw [ae_map_iff (b.meas n).aemeasurable hA.compl,
    ae_withDensity_iff ((b.measurable n).pow_const (2:ℕ)).ennreal_ofReal]
  simp only [ne_eq,ENNReal.ofReal_eq_zero,not_le,sq_pos_iff]

/-- A change can use an arbitrarily large number of nearby chart centers.
The matching is pointwise on the old positive cutoff. -/
structure Changes (j : H →L[ℝ] E) (J : ℝ) (u : Ω → Ω) where
  K : ℕ → ℕ → E → H
  bound : ∀ i n, ∃ B M, Small Set.univ (K i n) B M ∧ M^2 * J < 1
  cover : ∀ i z, b.χ i z ≠ 0 → ∃ n k,
    b.χ k (z + j (K i n z)) ≠ 0 ∧ b.π k (z + j (K i n z)) = u (b.π i z)

theorem quasi [IsFiniteMeasure γ] (g : Series γ j J) {u : Ω → Ω}
    (hu : Measurable u) (v : b.Changes j J u) :
    Measure.QuasiMeasurePreserving u (b.law γ) (b.law γ) := by
  refine ⟨hu,Measure.AbsolutelyContinuous.mk fun A hA h => ?_⟩
  rw [Measure.map_apply hu hA,b.null (hu hA)]
  intro i
  have good (n : ℕ) :
      Measure.QuasiMeasurePreserving (fun z => z+j (v.K i n z)) γ γ := by
    obtain ⟨B,M,hk,hl⟩ := v.bound i n
    refine ⟨measurable_id.add (j.measurable.comp hk.measurable),?_⟩
    simpa only [imageLaw,Measure.restrict_univ] using g.ac hk hl
  have he := ae_all_iff.mpr ((b.null hA).mp h)
  filter_upwards [ae_all_iff.mpr fun n => (good n).ae he] with z hz
  intro hp
  obtain ⟨n,k,hk,hu'⟩ := v.cover i z hp
  exact fun hw => hz n k hk (hu'.symm ▸ hw : b.π k (z+j (v.K i n z)) ∈ A)

end Bank
end Gaussian
#print axioms Gaussian.Bank.null
#print axioms Gaussian.Bank.quasi
end ADM.GraphKinematics
