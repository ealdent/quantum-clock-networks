import GowdyBinaryRecord
import GowdyBits

/-! # Infinite records for commuting unitary readouts

The finite laws are the original unnormalized branch weights, including at
the zero vector. The normalization inside the interval encoder is canceled
by scaling its pushforward by the squared norm of the input.
-/

noncomputable section
namespace ADM.Gowdy.Binary
open MeasureTheory Set
open scoped ENNReal
set_option maxHeartbeats 700000
set_option maxRecDepth 2200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The measure on all bit sequences produced by this input. -/
def recordLaw (U : ℕ → H ≃ₗᵢ[ℂ] H) (x : H) : Measure (ℕ → Bool) :=
  ENNReal.ofReal (‖x‖^2) • Bits.law (fun n e => (joint U n).born x e / ‖x‖^2)

instance record_finite (U : ℕ → H ≃ₗᵢ[ℂ] H) (x : H) : IsFiniteMeasure (recordLaw U x) := by
  constructor
  rw [recordLaw, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.ofReal_lt_top

theorem record_zero (U : ℕ → H ≃ₗᵢ[ℂ] H) : recordLaw U 0 = 0 := by
  simp [recordLaw]

variable {U : ℕ → H ≃ₗᵢ[ℂ] H}

theorem record_mass (h : ∀ i j x, U i (U j x) = U j (U i x)) (x : H) (N : ℕ)
    (S : Finset (Fin N → Bool)) :
    (recordLaw U x).real {ω | Bits.prefix N ω ∈ S} = (joint U N).mass x S := by
  by_cases hx : x = 0
  · subst x
    simp [record_zero, measureReal_def, Single.Instrument.mass, Single.Instrument.born]
  let p := fun n e => (joint U n).born x e / ‖x‖^2
  have hn : ‖x‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  have hp (n : ℕ) (e : Fin n → Bool) : 0 ≤ p n e := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have h0 (e : Fin 0 → Bool) : p 0 e = 1 := by
    simp only [p, Single.Instrument.born, joint, branch, ContinuousLinearMap.one_apply,
      div_self hn]
  have hs (n : ℕ) (e : Fin n → Bool) :
      p (n+1) (append false e) + p (n+1) (append true e) = p n e := by
    simp only [p, ← add_div, split h]
  rw [recordLaw, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _), ← measureReal_def,
    Bits.law_prefix p hp h0 hs, Finset.mul_sum, Single.Instrument.mass]
  exact Finset.sum_congr rfl fun e _ => mul_div_cancel₀ _ hn

theorem record_born (h : ∀ i j x, U i (U j x) = U j (U i x)) (x : H) (N : ℕ)
    (e : Fin N → Bool) :
    (recordLaw U x).real {ω | Bits.prefix N ω = e} = (joint U N).born x e := by
  simpa only [Finset.mem_singleton, Single.Instrument.mass, Finset.sum_singleton]
    using record_mass h x N {e}

theorem record_total (h : ∀ i j x, U i (U j x) = U j (U i x)) (x : H) :
    (recordLaw U x).real Set.univ = ‖x‖^2 := by
  simpa only [Finset.mem_univ, Set.setOf_true, Single.Instrument.mass, Single.Instrument.born,
    joint, branch_unit]
    using record_mass h x 0 Finset.univ

theorem record_prob (h : ∀ i j x, U i (U j x) = U j (U i x)) {x : H} (hx : ‖x‖ = 1) :
    IsProbabilityMeasure (recordLaw U x) := by
  rw [isProbabilityMeasure_iff, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
    ← measureReal_def, record_total h, hx, one_pow, ENNReal.ofReal_one]

theorem record_moment (h : ∀ i j x, U i (U j x) = U j (U i x)) (x : H) (N : ℕ)
    (f : (Fin N → Bool) → ℝ) :
    Integrable (fun ω => f (Bits.prefix N ω)) (recordLaw U x) ∧
      (∫ ω, f (Bits.prefix N ω) ∂recordLaw U x) = ∑ e, f e * (joint U N).born x e := by
  let A := fun e : Fin N → Bool => {ω | Bits.prefix N ω = e}
  let g := fun e => (A e).indicator (fun _ => f e)
  have hm (e : Fin N → Bool) : MeasurableSet (A e) :=
    (measurableSet_singleton e).preimage (Bits.prefix_measurable N)
  have hi (e) (_ : e ∈ Finset.univ) : Integrable (g e) (recordLaw U x) :=
    (integrable_const (f e)).indicator (hm e)
  have he : (fun ω => f (Bits.prefix N ω)) = (fun ω => ∑ e, g e ω) := by
    funext ω
    rw [Finset.sum_eq_single (Bits.prefix N ω)]
    · simp [g, A]
    · intro e _ hne
      exact (Set.indicator_of_notMem (show ω ∉ A e from Ne.symm hne) _)
    · simp
  rw [he]
  refine ⟨integrable_finset_sum _ hi, ?_⟩
  rw [integral_finset_sum _ hi]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hb : (recordLaw U x).real (A e) = (joint U N).born x e := record_born h x N e
  exact (integral_indicator_const (μ := recordLaw U x) (f e) (hm e)).trans
    (by rw [hb, smul_eq_mul, mul_comm])

#print axioms recordLaw
#print axioms record_finite
#print axioms record_zero
#print axioms record_mass
#print axioms record_born
#print axioms record_total
#print axioms record_prob
#print axioms record_moment

end ADM.Gowdy.Binary
