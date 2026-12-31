import MovingGaugeAmbient
import DiffJetCoefficients
import DeSitterFlowLattice

/-! # The trace budget on the actual three-dimensional Fourier lattice -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {μ : Measure E} {O : Set E} {K : E → H} {J M B : ℝ}
open DiffJet.Three
open Quantum.HJ.Flow.DeSitter (freq fourth_sum Label freq_sq freq_pos lengthSq)

private theorem scalar_trace : Summable (fun k : Frequency => (weight k)⁻¹ ^ 2) := by
  classical
  let S : Set Frequency := {0}
  apply (summable_subtype_and_compl (s:=S)).mp
  constructor
  · haveI : Finite S := Set.finite_singleton 0
    letI := Fintype.ofFinite S
    exact (hasSum_fintype _).summable
  let m (k : ↥Sᶜ) : Label :=
    (⟨(k.val 0,k.val 1,k.val 2),by
      intro he
      apply k.property
      change k.val = 0
      simp only [Prod.mk_eq_zero] at he
      funext i
      fin_cases i <;> simp [he.1,he.2.1,he.2.2]⟩,0)
  have hm : Function.Injective m := by
    intro k l h
    have he := congrArg (fun b : Label => b.1.val) h
    change (k.val 0,k.val 1,k.val 2) = (l.val 0,l.val 1,l.val 2) at he
    simp only [Prod.mk.injEq] at he
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [he.1,he.2.1,he.2.2]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
    (fourth_sum.comp_injective hm)
  change (weight k.val)⁻¹ ^ 2 ≤ 1 / freq (m k)^4
  have hw : weight k.val = 1 + freq (m k)^2 := by
    rw [freq_sq,weight,Fin.sum_univ_three]
    rfl
  have hp := freq_pos (m k)
  rw [hw,inv_pow,one_div,show freq (m k)^4 = (freq (m k)^2)^2 by ring]
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) _

abbrev Channel (p : ℕ) := Fin p × Frequency

def sigma {p : ℕ} (i : Channel p) := (weight i.2)⁻¹

def budget (p : ℕ) := ∑' i : Channel p, sigma i ^ 2

theorem trace (p : ℕ) : Summable (fun i : Channel p => sigma i ^ 2) := by
  have h := (hasSum_fintype (fun _ : Fin p => (1:ℝ))).summable.mul_of_nonneg scalar_trace
    (fun _ => zero_le_one) (fun _ => sq_nonneg _)
  simpa only [sigma,one_mul] using h

theorem budget_nonneg (p : ℕ) : 0 ≤ budget p := tsum_nonneg fun _ => sq_nonneg _

variable {j : H →L[ℝ] E} {p : ℕ}

omit [MeasurableSpace H] [BorelSpace H] [BorelSpace E] [SecondCountableTopology E] in
theorem column_test (W : Window μ H J) (P : Display W j)
    (i : Fin W.n ↪ Channel p)
    (h : ∀ x ∈ O, ∀ l, ‖fderiv ℝ (j ∘ K) x (P.T (EuclideanSpace.basisFun (Fin W.n) ℝ l))‖
      ≤ M*sigma (i l)) :
    Columns P O K (M^2*budget p) := by
  intro x hx
  have hs := (trace p).sum_le_tsum (Finset.univ.map i) (fun _ _ => sq_nonneg _)
  rw [Finset.sum_map] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (sq_nonneg M))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h x hx l) _

theorem Series.sobolev [IsFiniteMeasure μ]
    (G : Series μ j J) (P : ∀ n, Display (G.W n) j)
    (i : ∀ n, Fin (G.W n).n ↪ Channel p) (h : Ambient j O K B)
    (hm : ∀ n, ∀ x ∈ O, ∀ l, ‖fderiv ℝ (j ∘ K) x
      ((P n).T (EuclideanSpace.basisFun (Fin (G.W n).n) ℝ l))‖ ≤ M*sigma (i n l))
    (hd : M^2 * budget p < 1) :
    Dual μ (imageLaw μ O j K) (price B (M^2 * budget p)) :=
  G.ambient P h hd (fun n => column_test _ (P n) (i n) (hm n))

#print axioms trace
#print axioms column_test
#print axioms Series.sobolev
end ADM.MovingGauge
