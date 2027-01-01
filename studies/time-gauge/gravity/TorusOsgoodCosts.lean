import TorusOsgoodProduct

/-! # Exact energies of the two weighted Gaussian decompositions -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
open AntiWick.Infinite (analyze law plane density coeff mode)
open Bargmann (mono)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 650000
variable {κ : Type}

open AntiWick.Infinite (factorials)
variable [Fintype κ] [DecidableEq κ]

open AntiWick.Infinite (operator_inner analyze_basis mode_ae resolution_sq)


def meanSq (x : Fock κ) (f : (κ → ℂ) → ℝ) : ℝ :=
  ∫ z, f z * ‖analyze κ x z‖^2 ∂law κ

def meanOK (x : Fock κ) (f : (κ → ℂ) → ℝ) : Prop :=
  Integrable (fun z => f z * ‖analyze κ x z‖^2) (law κ)

omit [Fintype κ] in
theorem meanSq_bound {x : Fock κ} {f : (κ → ℂ) → ℝ} {b : ℝ}
    (hf : meanOK x f) (hb : ∀ z, f z ≤ b) :
    meanSq x f ≤ b * ‖x‖^2 := by
  rw [← resolution_sq x,← integral_const_mul]
  have hi : Integrable (fun z => ‖analyze κ x z‖^2) (law κ) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  exact integral_mono hf (hi.const_mul _) fun z =>
    mul_le_mul_of_nonneg_right (hb z) (sq_nonneg _)

omit [Fintype κ] in
theorem Envelope.sq_int (f : Envelope κ) (x : Fock κ) :
    meanOK x (fun z => ‖f.val z‖^2) := by
  have h : Integrable (fun z => ‖f.mult x z‖^2) (law κ) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  refine h.congr ?_
  filter_upwards [f.mult_ae x] with z hz
  rw [hz,norm_mul,mul_pow]

omit [Fintype κ] in
theorem Envelope.sq (f : Envelope κ) (x : Fock κ) :
    ‖f.mult x‖^2 = meanSq x (fun z => ‖f.val z‖^2) := by
  apply Complex.ofReal_injective
  rw [meanSq,← integral_complex_ofReal,Complex.ofReal_pow]
  change (RCLike.ofReal ‖f.mult x‖ : ℂ)^2 = _
  rw [← inner_self_eq_norm_sq_to_K,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.mult_ae x] with z hz
  rw [hz,inner_self_eq_norm_sq_to_K,norm_mul,← mul_pow,Complex.ofReal_pow]
  rfl

omit [Fintype κ] in
theorem sq_sum {β : Type} (x : Fock κ) (g : β → Envelope κ) (s : Finset β) :
    meanOK x (fun z => ∑ i ∈ s, ‖(g i).val z‖^2) ∧
    (∑ i ∈ s, ‖(g i).mult x‖^2) = meanSq x (fun z => ∑ i ∈ s, ‖(g i).val z‖^2) := by
  have h : ∀ i ∈ s, Integrable (fun z => ‖(g i).val z‖^2 * ‖analyze κ x z‖^2) (law κ) :=
    fun i _ => (g i).sq_int x
  simp only [meanOK,meanSq,Finset.sum_mul,Envelope.sq]
  exact ⟨integrable_finset_sum _ h,(integral_finset_sum _ h).symm⟩

def firstCost (S : Finset κ) (F : Symbol2 κ) (z : κ → ℂ) : ℝ :=
  ∑ i ∈ S, ‖(F.grad i).val z‖^2

def secondCost (S : Finset κ) (F : Symbol2 κ) (z : κ → ℂ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, ‖(F.hess i j).val z‖^2

omit [Fintype κ] in
theorem first_sq (S : Finset κ) (F : Symbol2 κ) (x : Fock κ) :
    meanOK x (firstCost S F) ∧
    (∑ i ∈ S, ‖(F.grad i).mult x‖^2) = meanSq x (firstCost S F) := sq_sum x F.grad S

omit [Fintype κ] in
theorem second_sq (S : Finset κ) (F : Symbol2 κ) (x : Fock κ) :
    meanOK x (secondCost S F) ∧
    (∑ i ∈ S, ∑ j ∈ S, ‖(F.hess i j).mult x‖^2) = meanSq x (secondCost S F) := by
  simpa only [secondCost,Finset.sum_product] using
    sq_sum x (fun ij : κ × κ => F.hess ij.1 ij.2) (S ×ˢ S)

theorem first_sum (S : Finset κ) (F : Symbol2 κ) (x : Fock κ) :
    HasSum (fun r => (countOn S r:ℝ)*‖F.env.level r x‖^2) (meanSq x (firstCost S F)) := by
  rw [← (first_sq S F x).2,← Complex.hasSum_ofReal]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow]
  simpa only [overlap,inner_self_eq_norm_sq_to_K] using first_spectrum S F F x x

theorem second_sum (S : Finset κ) (F : Symbol2 κ) (x : Fock κ) :
    HasSum (fun r => (bands S).pairs r*‖F.env.level r x‖^2) (meanSq x (secondCost S F)) := by
  rw [← (second_sq S F x).2,← Complex.hasSum_ofReal]
  simp only [Bands.pairs,bands,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one]
  simpa only [overlap,inner_self_eq_norm_sq_to_K] using second_spectrum S F F x x

#print axioms first_sum
#print axioms second_sum
end ADM.Quantum.Osgood
