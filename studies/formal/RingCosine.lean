import Formal.RingFourier

/-!
Direct evaluation of the Haar-averaged cosine from the physical word
amplitudes. The reported angle is freely chosen at every leaf and edge.
-/
noncomputable section
namespace RingCosine
open RingHaar RingFourier RingForest RingScore
open MeasureTheory
open scoped ComplexConjugate

variable {E : Type*} [Fintype E] [DecidableEq E] (R : RingHaar.Ring E)

def cosine (u : ℂ) (i : E) (z : E → Circle) :=
  (conj (u * (edge R z i : ℂ))).re

omit [Fintype E] [DecidableEq E] in
theorem cosine_error (α : E → ℝ) (θ : ℝ) (i : E) :
    cosine R (Circle.exp θ) i (fun j => Circle.exp (-α j)) =
      Real.cos (θ - (α i - α (R.next i))) := by
  rw [cosine,edge,Complex.conj_re,← Circle.exp_sub,← Circle.coe_mul,← Circle.exp_add,
    Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
  congr 1
  ring

def coefficient (b : Finset E → ℂ) (U : Report E) (i : E) (s t : Finset E) :=
  term b s * conj (U.value i * term b t)

def crossTerm (b : Finset E → ℂ) (U : Report E) (i : E) (s t : Finset E) (z : E → Circle) :=
  coefficient b U i s t * (harmonic R (delta i s t) z : ℂ)

theorem expand [Nonempty E] (b : Finset E → ℂ) (U : Report E) (i : E) (z : E → Circle) :
    ‖wave R b z‖^2 * cosine R (U.value i) i z =
      (∑ s ∈ upper E, ∑ t ∈ lower E, crossTerm R b U i s t z).re := by
  have h : (↑(‖wave R b z‖^2) : ℂ) = wave R b z * conj (wave R b z) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [cosine,← Complex.re_ofReal_mul,h]
  congr 1
  conv_lhs =>
    lhs
    lhs
    rw [merge R b z ∅ (Or.inl rfl)]
  rw [merge R b z Finset.univ (Or.inr rfl),map_sum,Finset.sum_mul_sum]
  simp only [upper,lower,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  rw [crossTerm,coefficient,character_delta,div_eq_mul_inv,div_eq_mul_inv,
    Circle.coe_mul,Circle.coe_mul,Circle.coe_inv_eq_conj,Circle.coe_inv_eq_conj]
  simp only [map_mul]
  ring

theorem integrable_term (b : Finset E → ℂ) (U : Report E) (i : E) (s t : Finset E) :
    Integrable (crossTerm R b U i s t) (prior E) :=
  (harmonic_integrable R _).const_mul _

theorem one_term (b : Finset E → ℂ) (U : Report E) (i : E)
    {s t : Finset E} (hs : s ∈ upper E) (ht : t ∈ lower E) :
    (∫ z, crossTerm R b U i s t z ∂prior E) =
      if i ∈ s ∧ t = s.erase i then coefficient b U i s t else 0 := by
  unfold crossTerm
  rw [integral_const_mul,transition R i hs ht]
  split <;> simp

theorem one_source (b : Finset E → ℂ) (U : Report E) (i : E)
    {s : Finset E} (hs : s ∈ upper E) :
    (∫ z, ∑ t ∈ lower E, crossTerm R b U i s t z ∂prior E) =
      if i ∈ s then coefficient b U i s (s.erase i) else 0 := by
  have ok : s.erase i ∈ lower E := by
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    intro h
    exact Finset.notMem_erase i s (by rw [h]; exact Finset.mem_univ _)
  rw [integral_finset_sum _ (fun t _ => integrable_term R b U i s t)]
  calc
    _ = ∑ t ∈ lower E, if i ∈ s ∧ t = s.erase i then coefficient b U i s t else 0 :=
      Finset.sum_congr rfl fun t ht => one_term R b U i hs ht
    _ = _ := by
      by_cases a : i ∈ s
      · simp only [a,true_and,if_true,Finset.sum_ite_eq',ok]
      · simp [a]

theorem coefficient_real (b : Finset E → ℂ) (U : Report E) (i : E) (s : Finset E) :
    (coefficient b U i s (s.erase i)).re = rate i s * moment b U i s := by
  rw [coefficient,term,term,rate,moment,← Complex.re_ofReal_mul,Complex.ofReal_mul]
  simp only [map_mul,Complex.conj_ofReal]
  congr 1
  ring

theorem edge_integral [Nonempty E] (b : Finset E → ℂ) (U : Report E) (i : E) :
    (∫ z, ‖wave R b z‖^2 * cosine R (U.value i) i z ∂prior E) =
      ∑ s ∈ targets i, rate i s * moment b U i s := by
  let g (s : Finset E) (z : E → Circle) := ∑ t ∈ lower E, crossTerm R b U i s t z
  have a (s : Finset E) : Integrable (g s) (prior E) :=
    integrable_finset_sum _ fun t _ => integrable_term R b U i s t
  have full := integrable_finset_sum (upper E) (fun s _ => a s)
  simp only [expand]
  change (∫ z, Complex.reCLM (∑ s ∈ upper E, g s z) ∂prior E) = _
  rw [Complex.reCLM.integral_comp_comm full,integral_finset_sum _ (fun s _ => a s)]
  change (∑ s ∈ upper E, ∫ z, g s z ∂prior E).re = _
  rw [Complex.re_sum]
  have eq : (upper E).filter (fun s => i ∈ s) = targets i := by
    ext s
    rw [Finset.mem_filter,target_mem]
    exact ⟨fun h => h.2,fun h =>
      ⟨Finset.mem_erase.mpr ⟨Finset.ne_empty_of_mem h,Finset.mem_univ _⟩,h⟩⟩
  rw [← eq,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s hs
  unfold g
  rw [one_source R b U i hs]
  split
  · exact coefficient_real _ _ _ _
  · exact Complex.zero_re

/-- Conditional density of the Born probability under the full-input
trace law is ‖wave‖² / (2^N r). This is its integrated average cosine. -/
def physical (b : Finset E → ℂ) (U : Report E) (r : ℝ) :=
  (∑ i, ∫ z, ‖wave R b z‖^2 * cosine R (U.value i) i z ∂prior E) /
    RingScore.scale (Fintype.card E) r

theorem first_moment [Nonempty E] (b : Finset E → ℂ) (U : Report E) (r : ℝ) :
    physical R b U r = leafScore b U r := by
  simp only [physical,leafScore,edge_integral,sumScore]

end RingCosine
