import Formal.RingReady
import Formal.RingCost

/-!
Finite operational semantics on the original input. A terminal row
reports a unit phase on every edge. A local split changes one positive
effect and sums exactly to the parent at that site. All edge payoffs
are unnormalized Haar integrals, summed over the actual outcomes.
-/
noncomputable section
namespace RingRun
open RingObservation RingAffine RingGram RingForest RingCosine RingFourier
open RingHaar RingTrace RingPlay RingStation RingGraph RingScore MeasureTheory

variable {I E K J : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    [Fintype J] [Fintype K] [Nonempty K]
    {e : Basis E J K} {R : RingHaar.Ring E} {M : States E K} {x : E → ℝ}

def mean (x : E → ℝ) := (∑ i, x i) / (Fintype.card E : ℝ)
def identity (E K : Type) [DecidableEq K] : States E K := fun _ => 1

def contribution (R : RingHaar.Ring E) (b : Finset E → ℂ) (U : Report E) (i : E) : ℝ :=
  (∫ z, ‖wave R b z‖^2 * cosine R (U.value i) i z ∂prior E) / 2 ^ Fintype.card E

omit [DecidableEq E] [Nonempty E] in
theorem average (R : RingHaar.Ring E) (b : Finset E → ℂ) (U : Report E) :
    mean (contribution R b U) = physical R b U 1 := by
  simp only [mean,contribution,physical,scale,mul_one,← Finset.sum_div]
  ring

omit [DecidableEq E] [Nonempty E] in
theorem mean_sum [Fintype I] (f : I → E → ℝ) : mean (∑ i, f i) = ∑ i, mean (f i) := by
  simp only [mean,Finset.sum_apply,← Finset.sum_div]
  rw [Finset.sum_comm]

omit [DecidableEq E] in
theorem constant (r : ℝ) : mean (fun _ : E => r) = r := by
  rw [mean,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

/-- Nodes are unnormalized pulled-back input effects, so hidden local
    memories do not require a bound on output dimension. -/
inductive Run (e : Basis E J K) (R : RingHaar.Ring E) : States E K → (E → ℝ) → Prop
  | row (v : Rows E K) (U : Report E) :
      Run e R (rank v) (contribution R (signal e v) U)
  | split {I : Type} [Fintype I] {a : E} {M : States E K} {N : I → States E K}
      {x : I → E → ℝ} (ok : Positive M) (same : ∀ i, Change a M (N i))
      (sum : ∑ i, N i a = M a) (each : ∀ i, Run e R (N i) (x i)) :
      Run e R M (∑ i, x i)

theorem Run.ready (h : Run e R M x) : Ready e R M (mean x) := by
  induction h with
  | row v U => rw [average]; exact Ready.leaf _ _ _ _
  | split ok same total _ ih =>
    rw [mean_sum]
    exact Ready.split ok same total ih

theorem Run.normalized [DecidableEq K] (h : Run e R (identity E K) x) :
    Nonempty (Plan e R (reference E K) (mean x)) := by
  have z : charge (identity E K) = 1 := charge_identity
  have plan := h.ready.plan (by rw [z]; norm_num)
  rw [z,div_one] at plan
  have root : normal (identity E K) = reference E K := normal_identity
  rwa [root] at plan

theorem Run.fixed {n : ℕ} {X : Links E (Fin n)}
    (h : Run (basis R X) R (identity E _) x) : mean x ∈ RingCost.fixed.{0} R X := by
  obtain ⟨P⟩ := h.normalized
  exact ⟨_,P.T,P.H,P.s,P.o,trial P,P.result.symm⟩

def outcomes (R : RingHaar.Ring E) (k : ℕ) : Set (E → ℝ) :=
  {y | ∃ n ≤ k, ∃ X : Links E (Fin n), Run (basis R X) R (identity E _) y}

/-- The closure is in the original vector of edge scores. -/
def attainable (R : RingHaar.Ring E) (k : ℕ) :=
  _root_.closure (convexHull ℝ (outcomes R k))

omit [DecidableEq E] [Nonempty E] in
theorem mean_cont : Continuous (mean (E := E)) := by unfold mean; fun_prop

omit [DecidableEq E] [Nonempty E] in
theorem mean_half (r : ℝ) : Convex ℝ {x : E → ℝ | mean x ≤ r} := by
  intro f hf g hg a b ha hb total
  change mean f ≤ r at hf
  change mean g ≤ r at hg
  change mean (a • f + b • g) ≤ r
  have eq : mean (a • f + b • g) = a * mean f + b * mean g := by
    simp only [mean,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,add_div,mul_div_assoc]
  rw [eq]
  exact (add_le_add (mul_le_mul_of_nonneg_left hf ha)
    (mul_le_mul_of_nonneg_left hg hb)).trans_eq (by rw [← add_mul,total,one_mul])

theorem score_gap (R : RingHaar.Ring E) (many : 4 ≤ Fintype.card E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k < RingCost.threshold (Fintype.card E),
      ∀ y ∈ attainable R k, mean y ≤ optimum (Fintype.card E) - δ := by
  obtain ⟨δ,p,b⟩ := RingCost.uniform.{0} R many
  refine ⟨δ,p,?_⟩
  intro k low
  suffices attainable R k ⊆ {y | mean y ≤ optimum (Fintype.card E) - δ} from fun _ h => this h
  apply closure_minimal _ (isClosed_le mean_cont continuous_const)
  apply convexHull_min _ (mean_half _)
  rintro y ⟨n,hn,X,h⟩
  exact b _ low (RingCost.member R hn h.fixed)

def reaches (R : RingHaar.Ring E) (k : ℕ) :=
  (fun _ : E => optimum (Fintype.card E)) ∈ attainable R k

theorem lower (many : 4 ≤ Fintype.card E) {k : ℕ} (h : reaches R k) :
    RingCost.threshold (Fintype.card E) ≤ k := by
  obtain ⟨δ,p,b⟩ := score_gap R many
  by_contra! low
  have d := b k low _ h
  rw [constant] at d
  exact (sub_lt_self _ p).not_ge d

end RingRun
