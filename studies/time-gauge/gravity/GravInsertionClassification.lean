import GravInsertionCompatible
import GravInsertionRank

/-! # Exactly the θ-compatible actions are strong limits of position insertions -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense law_pos)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480

def cutColumns (b : ℕ → ℕ → Bivariate) (i : ℕ) : Bivariate →ₗ[ℂ] Space :=
  ∑ k ∈ Finset.range i, rank k (b k i)

theorem cutColumns_reachable (u : Interaction) (r : Critical u)
    (b : ℕ → ℕ → Bivariate) (i : ℕ) :
    Realizable u r (cutColumns b i) := by
  have e : (fun p => cutColumns b i (universal u r p)) =
      ∑ k ∈ Finset.range i, (fun p => rank k (b k i) (universal u r p)) := by
    funext p
    rw [cutColumns,LinearMap.sum_apply,Finset.sum_apply]
  rw [Realizable,e]
  exact (reachable u r).sum_mem (fun k _ => realize_rank u r k (b k i))

theorem cutColumns_apply (b : ℕ → ℕ → Bivariate) (i n m : ℕ) (c : ℂ) (hi : m < i) :
    cutColumns b i (monomial n (monomial m c)) = c • J (b m i * X^n) := by
  rw [cutColumns,LinearMap.sum_apply,Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr hi)]
  · rw [rank_monomial,coeff_monomial,if_pos rfl]
  intro k _ hk
  rw [rank_monomial,coeff_monomial,if_neg (Ne.symm hk),zero_smul]

variable {V : Bivariate → Space}

theorem Compatible.truncated (h : Compatible V) :
    ∃ b : ℕ → ℕ → Bivariate, ∀ p, Tendsto (fun i => cutColumns b i p) atTop (𝓝 (V p)) := by
  choose b hb using fun m : ℕ => h.column (C (X^m))
  refine ⟨b,fun p => ?_⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,h.add]
    exact hp.add hq
  | monomial n q =>
    induction q using Polynomial.induction_on' with
    | add a b ha hb =>
      simp only [map_add,h.add]
      exact ha.add hb
    | monomial m c =>
      have e : monomial n (monomial m c) = c • (C (X^m) * (X:Bivariate)^n) := by
        rw [C_mul_X_pow_eq_monomial]
        apply Polynomial.ext
        intro j
        rw [coeff_monomial,coeff_smul,coeff_monomial,← C_mul_X_pow_eq_monomial,C_mul']
        split <;> simp
      have ht := (hb m n).const_smul c
      rw [← h.smul,← e] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop m] with i hi
      exact (cutColumns_apply b i n m c hi).symm

theorem Compatible.realizable (u : Interaction) (r : Critical u) (h : Compatible V) :
    Realizable u r V := by
  obtain ⟨b,hb⟩ := h.truncated
  exact realize_limit u r V (fun i => cutColumns b i) (cutColumns_reachable u r b) hb

theorem strong_classification (u : Interaction) (r : Critical u) :
    (∃ l : Filter (Test u), l.NeBot ∧ Strong u r l id V) ↔ Compatible V := by
  constructor
  · rintro ⟨l,hl,h⟩
    exact (h.incoming u r).compatible
  exact fun h => (strong_iff u r V).mp (h.realizable u r)

theorem weak_classification (u : Interaction) (r : Critical u) :
    (∃ l : Filter (Test u), l.NeBot ∧ Incoming u r l id V) ↔ Compatible V := by
  constructor
  · rintro ⟨l,hl,h⟩
    exact h.compatible
  intro h
  obtain ⟨l,hl,hc⟩ := (strong_classification u r).mpr h
  exact ⟨l,hl,hc.incoming u r⟩

#print axioms cutColumns_apply
#print axioms Compatible.truncated
#print axioms Compatible.realizable
#print axioms strong_classification
#print axioms weak_classification
end ADM.Quantum.GravJoint.Local
