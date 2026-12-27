import Frontiers.path_capacity.extensions.Finite
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Support

/-! Specialization to a Borel measure on a compact real interval.
A finite integral gives a uniform bound on all finite subcollections.
Only after exhaustion is proved do we replace the integral by a sum. -/
namespace PathContact
open MeasureTheory Set Filter
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : Data E} {μ : Measure ℝ}

/-- Almost-everywhere saturation, with continuity, suffices on support. -/
theorem zero_on_support {q : ℝ → ℝ} (cont : Continuous q) (zero : ∀ᵐ t ∂μ, q t = 0) :
    ∀ t ∈ μ.support, q t = 0 :=
  fun _ ht => Measure.support_subset_of_isClosed (isClosed_eq cont continuous_const) zero ht

theorem compact_support {L : ℝ} (inside : ∀ᵐ t ∂μ, t ∈ Icc 0 L) : IsCompact μ.support :=
  isCompact_Icc.of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed isClosed_Icc inside)

def moment (d : Data E) (μ : Measure ℝ) : ℝ := ∫ t, ‖d.h t‖^2 ∂μ

omit [InnerProductSpace ℝ E] in
theorem sum_spend (p : ∀ t, d.p t = μ.real {t}) (int : Integrable (fun t => ‖d.h t‖^2) μ)
    (I : Finset ℝ) : (∑ t ∈ I, spend d t) = ∫ t in (I : Set ℝ), ‖d.h t‖^2 ∂μ := by
  rw [integral_finset I _ int.integrableOn]
  simp only [spend,p,smul_eq_mul]

omit [InnerProductSpace ℝ E] in
theorem allowance (p : ∀ t, d.p t = μ.real {t}) (int : Integrable (fun t => ‖d.h t‖^2) μ) :
    Budget d (moment d μ) := by
  intro I _
  rw [sum_spend p int]
  exact setIntegral_le_integral int (Eventually.of_forall fun _ => sq_nonneg _)

/-- Count the support of μ directly. There is no discrete, countable
or lower bound on point masses in the hypotheses. -/
theorem finite_measure_support (law : Laws d) (s : d.S = μ.support)
    (p : ∀ t, d.p t = μ.real {t}) (int : Integrable (fun t => ‖d.h t‖^2) μ) :
    μ.support.Finite := by
  rw [← s]
  exact finite_support law (allowance p int)

theorem exact_count (law : Laws d) (s : d.S = μ.support)
    (p : ∀ t, d.p t = μ.real {t}) (int : Integrable (fun t => ‖d.h t‖^2) μ) :
    ∃ I : Finset ℝ, (I : Set ℝ) = μ.support ∧
      moment d μ = 2*((I.card : ℝ)-1)*d.b^2/d.p 0 ∧
      0 < μ.real {0} ∧ μ.real {d.L} = μ.real {0} ∧
      ∀ t ∈ I, 0 < μ.real {t} := by
  obtain ⟨J,e⟩ := exhaustion law (allowance p int)
  let I := full d J
  have cover : (I : Set ℝ) = μ.support := (covers e).trans s
  have mass : 0 < d.p 0 := (initial law).1
  refine ⟨I,cover,?_,by rw [← p]; exact mass,by rw [← p, ← p]; exact e.2.2.1,?_⟩
  · have ae : ∀ᵐ t ∂μ, t ∈ (I : Set ℝ) := by rw [cover]; exact Measure.support_mem_ae
    have eq := sum_spend p int I
    rw [Measure.restrict_eq_self_of_ae_mem ae] at eq
    unfold moment
    rw [← eq]
    obtain ⟨k,c⟩ := endpoint_half law e
    dsimp [I]
    rw [k,c]
    push_cast
    ring
  · intro t ht
    rw [← p]
    have mem : t ∈ d.S := by rw [s,← cover]; exact ht
    rcases (e.2.1 t).mp mem with rfl|rfl|j
    · exact mass
    · exact e.2.2.1.symm ▸ mass
    · exact (e.1 t j).2.2.1

theorem norm_prior [IsProbabilityMeasure μ] {I : Finset ℝ} (eq : (I : Set ℝ) = μ.support) :
    ∑ t ∈ I, μ.real {t} = 1 := by
  have ae : ∀ᵐ t ∂μ, t ∈ (I : Set ℝ) := by rw [eq]; exact Measure.support_mem_ae
  have r := integral_finset I (fun _ => (1:ℝ)) (integrable_const 1 : Integrable (fun _ => (1:ℝ)) μ).integrableOn
  rw [Measure.restrict_eq_self_of_ae_mem ae] at r
  simpa using r.symm

end
end PathContact
