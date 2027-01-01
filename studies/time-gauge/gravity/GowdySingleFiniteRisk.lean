import GowdySingleSharp
import GowdySingleFiniteInput

/-! # Uniform reliability with a hard occupation ceiling -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Endpoints.Tomography (logs UniqueDiagonal)

/-- Probability comparison for arbitrary inputs on one and the same instrument. -/
theorem Instrument.nearby {A : Type} [Fintype A] (B : Instrument A fixed) (x y : fixed)
    (F : Finset A) :
    B.mass x F ≤ 2 * B.mass y F + 2 * ‖x - y‖^2 := by
  have hi (i : A) : B.born x i ≤ 2 * B.born y i + 2 * B.born (x-y) i := by
    have h := norm_le_norm_sub_add (B.branch i x) (B.branch i y)
    have he := pow_le_pow_left₀ (norm_nonneg _) h 2
    unfold Instrument.born
    rw [map_sub]
    nlinarith only [he,sq_nonneg (‖B.branch i x - B.branch i y‖ - ‖B.branch i y‖)]
  have h := Finset.sum_le_sum (s:=F) (fun i _ => hi i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
  rw [←B.unit (x-y)]
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)) (by norm_num)))

theorem Reader.nearby (T : Reader) (x y : fixed) (z : Point) (δ : ℝ) :
    T.failure x z δ ≤ 2*T.failure y z δ + 2*‖x-y‖^2 := by
  have h := T.device.nearby (evolve z.1 z.2 x) (evolve z.1 z.2 y) (missed T.table z δ)
  rw [← map_sub,LinearIsometryEquiv.norm_map] at h
  exact h

def UniformRate (K : Set Point) (x : ℝ → fixed) (T : ℝ → Reader) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
    ∀ z ∈ K, (T r).failure (x r) z δ ≤ C / Real.sqrt r

theorem UniformRate.truncate {S : Finset ℕ} {K : Set Point} {T : ℝ → Reader}
    (h : UniformRate K (prepared S) T) : UniformRate K (finiteInput S) T := by
  intro δ hd
  obtain ⟨C,hp,hb⟩ := h δ hd
  refine ⟨2*C+32*S.card,by positivity,fun r hr z hz => ?_⟩
  refine ((T r).nearby _ (prepared S r) z δ).trans ?_
  have hp' := zero_lt_one.trans_le hr
  have hl : Real.sqrt r ≤ r^2 := by
    nlinarith only [hr,Real.sq_sqrt hp'.le,sq_nonneg (Real.sqrt r-1),sq_nonneg (r-1)]
  have hc : ‖finiteInput S r - prepared S r‖^2 ≤ 16*S.card/Real.sqrt r :=
    (finiteInput_error S hr).trans (div_le_div_of_nonneg_left (by positivity)
      (Real.sqrt_pos.mpr hp') hl)
  refine (add_le_add (mul_le_mul_of_nonneg_left (hb r hr z hz) (by norm_num))
    (mul_le_mul_of_nonneg_left hc (by norm_num))).trans (le_of_eq ?_)
  ring

/-- A single finite detector on a single finite superposition. -/
def FiniteShot (K : Set Point) : Prop :=
  ∃ (S : Finset ℕ) (T : ℝ → Reader), UniformRate K (finiteInput S) T

theorem SingleShot.finite {K : Set Point} (h : SingleShot K) : FiniteShot K := by
  obtain ⟨S,T,h⟩ := h
  exact ⟨S,T,UniformRate.truncate h⟩

theorem FiniteShot.readable {K : Set Point} (h : FiniteShot K) : Readable K := by
  obtain ⟨S,T,h⟩ := h
  intro δ hd ε he
  obtain ⟨C,hC,h⟩ := h δ hd
  let r := 1 + (C/ε)^2
  have hr : 1 ≤ r := le_add_of_nonneg_right (sq_nonneg _)
  have hp : C / Real.sqrt r < ε := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (zero_lt_one.trans_le hr)),
      mul_comm,←div_lt_iff₀ he]
    exact (Real.lt_sqrt (by positivity)).mpr (lt_one_add _)
  refine ⟨Detector.ofInstrument _ (finiteInput_unit S hr) (T r).device (T r).table,?_⟩
  exact fun z hz => (h r hr z hz).trans_lt hp

theorem finite_iff (K : Set Point) :
    FiniteShot K ↔ IsCompact (closure K) ∧ UniqueDiagonal (closure K) :=
  ⟨fun h => (single_iff K).mp ((readable_iff K).mp h.readable),
    fun h => ((single_iff K).mpr h).finite⟩

#print axioms Reader.nearby
#print axioms finite_iff

end ADM.Gowdy.Single
