import GowdyBinaryExt
import GowdyBinaryLaw

/-! # Domination of entire record measures by bounded intertwiners

The pointwise difference between the scaled input weights and the
output weights is a consistent nonnegative family on finite strings.
Its extension supplies the difference measure even when the original
states have different norms. -/

noncomputable section
namespace ADM.Gowdy.Binary
open MeasureTheory Set
open scoped ENNReal
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

private theorem extend_weights (p : ∀ n : ℕ, (Fin n → Bool) → ℝ)
    (hp : ∀ n e, 0 ≤ p n e)
    (hs : ∀ n e, p (n+1) (append false e) + p (n+1) (append true e) = p n e) :
    ∃ μ : Measure (ℕ → Bool), IsFiniteMeasure μ ∧
      ∀ n (S : Finset (Fin n → Bool)), μ.real {ω | Bits.prefix n ω ∈ S} = ∑ e ∈ S, p n e := by
  let c := p 0 (fun _ => false)
  have hc : 0 ≤ c := hp _ _
  have h0 (e : Fin 0 → Bool) : p 0 e = c := congrArg (p 0) (Subsingleton.elim _ _)
  by_cases he : c = 0
  · have hz (n : ℕ) : ∑ e, p n e = 0 := by
      induction n with
      | zero => rw [Fintype.sum_unique, h0, he]
      | succ n ih =>
        rw [sum_append n, Finset.sum_comm]
        refine Eq.trans ?_ ih
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Fintype.sum_bool, add_comm, hs]
    refine ⟨0, inferInstance, fun n S => ?_⟩
    rw [show (0 : Measure (ℕ → Bool)).real {ω | Bits.prefix n ω ∈ S} = 0 by
      simp [measureReal_def]]
    refine le_antisymm (Finset.sum_nonneg (fun e _ => hp n e)) ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun e _ _ => hp n e)).trans (hz n).le
  let q := fun n e => p n e / c
  have hq (n : ℕ) (e : Fin n → Bool) : 0 ≤ q n e := div_nonneg (hp n e) hc
  have hq0 (e : Fin 0 → Bool) : q 0 e = 1 := by rw [show q 0 e = p 0 e / c from rfl, h0, div_self he]
  have hqs (n : ℕ) (e : Fin n → Bool) :
      q (n+1) (append false e) + q (n+1) (append true e) = q n e := by
    simp only [q, ← add_div, hs]
  refine ⟨ENNReal.ofReal c • Bits.law q, (Bits.law q).smul_finite ENNReal.ofReal_ne_top,
    fun n S => ?_⟩
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hc,
    Bits.law_prefix q hq hq0 hqs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_div_cancel₀ _ he

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {U : ℕ → H ≃ₗᵢ[ℂ] H} {V : ℕ → K ≃ₗᵢ[ℂ] K}

/-- Bounded linear intertwiners propagate through each amplitude. -/
theorem branch_intertwine_clm (T : H →L[ℂ] K) (h : ∀ i x, T (U i x) = V i (T x))
    (n : ℕ) (e : Fin n → Bool) (x : H) :
    T (branch U n e x) = branch V n e (T x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hp (b : Bool) : T (port (U n) b x) = port (V n) b (T x) := by
      simp only [port_apply, ContinuousLinearMap.map_smul_of_tower, map_add, h]
    rw [branch, branch, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ih, hp]

theorem branch_comm (T : H →L[ℂ] H) (h : ∀ i x, T (U i x) = U i (T x))
    (n : ℕ) (e : Fin n → Bool) (x : H) :
    T (branch U n e x) = branch U n e (T x) :=
  branch_intertwine_clm (U := U) (V := U) T h n e x

/-- The bound on each string extends to the whole record, even for
intertwiners between distinct spaces. -/
theorem record_intertwine_le (hU : ∀ i j x, U i (U j x) = U j (U i x))
    (hV : ∀ i j x, V i (V j x) = V j (V i x))
    (T : H →L[ℂ] K) (h : ∀ i x, T (U i x) = V i (T x)) (x : H) :
    recordLaw V (T x) ≤ ENNReal.ofReal (‖T‖^2) • recordLaw U x := by
  let p := fun n e => ‖T‖^2 * (joint U n).born x e - (joint V n).born (T x) e
  have hp (n : ℕ) (e : Fin n → Bool) : 0 ≤ p n e := by
    apply sub_nonneg.mpr
    change ‖branch V n e (T x)‖^2 ≤ ‖T‖^2 * ‖branch U n e x‖^2
    rw [← branch_intertwine_clm T h, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
  have hs (n : ℕ) (e : Fin n → Bool) :
      p (n+1) (append false e) + p (n+1) (append true e) = p n e := by
    simp only [p, sub_add_sub_comm, ← mul_add, split hU, split hV]
  obtain ⟨μ, hμ, hm⟩ := extend_weights p hp hs
  haveI : IsFiniteMeasure (ENNReal.ofReal (‖T‖^2) • recordLaw U x) :=
    (recordLaw U x).smul_finite ENNReal.ofReal_ne_top
  have he : μ + recordLaw V (T x) = ENNReal.ofReal (‖T‖^2) • recordLaw U x := by
    apply record_ext
    intro n S
    rw [measureReal_add_apply, hm, record_mass hV, measureReal_ennreal_smul_apply,
      ENNReal.toReal_ofReal (sq_nonneg _), record_mass hU]
    simp only [p, Single.Instrument.mass, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sub_add_cancel]
  rw [← he]
  exact Measure.le_add_left le_rfl

theorem record_le (hU : ∀ i j x, U i (U j x) = U j (U i x))
    (T : H →L[ℂ] H) (h : ∀ i x, T (U i x) = U i (T x)) (x : H) :
    recordLaw U (T x) ≤ ENNReal.ofReal (‖T‖^2) • recordLaw U x :=
  record_intertwine_le hU hU T h x

theorem record_null (hU : ∀ i j x, U i (U j x) = U j (U i x))
    (T : H →L[ℂ] H) (h : ∀ i x, T (U i x) = U i (T x)) (x : H)
    {S : Set (ℕ → Bool)} (hS : recordLaw U x S = 0) : recordLaw U (T x) S = 0 :=
  Measure.absolutelyContinuous_of_le_smul (record_le hU T h x) hS

#print axioms branch_intertwine_clm
#print axioms branch_comm
#print axioms record_intertwine_le
#print axioms record_le
#print axioms record_null

end ADM.Gowdy.Binary
