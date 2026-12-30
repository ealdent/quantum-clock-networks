import TorusUncertaintyStates
import TorusUncertaintyChart

/-! # Uniform high-frequency obstruction for the nonlinear torus chart -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Uncertainty
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace Real ENNReal
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
open TensorForm (Index K)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {h t : ℝ}

def penalty (h t : ℝ) (i : Index) := radius t i * Real.sqrt (2/(π * |h|))

theorem penalty_eq (ht : 0 < t) (h : ℝ) (i : Index) :
    excess h (radius t i) (radius t i) = penalty h t i := by
  rw [excess,penalty,show 2 * radius t i * radius t i / (π * |h|) =
    (radius t i)^2 * (2/(π*|h|)) by ring,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (radius_pos ht i).le]

theorem penalty_limit (h t : ℝ) : Tendsto (penalty h t) cofinite (𝓝 0) := by
  simpa only [zero_mul] using (radius_vanishes t).mul_const (Real.sqrt (2/(π*|h|)))

/-- Sum of two marginal probabilities measured on repetitions of one preparation. -/
def score (W : Weyl H h) (σ : Expectation H) (t : ℝ) (i : Index) :=
  σ.read (W.q.cut (window 0 (radius t i))) + σ.read (W.p.cut (window 0 (radius t i)))

theorem score_bound (W : Weyl H h) (σ : Expectation H) (hh : h ≠ 0) (ht : 0 < t) (i : Index) :
    score W σ t i ≤ 1 + penalty h t i := by
  rw [← penalty_eq ht]
  exact W.sum_bound σ hh (radius_pos ht i).le (radius_pos ht i).le 0 0

/-- The finite exceptional set can be chosen before choosing any representation or state. -/
theorem uniform (hh : h ≠ 0) (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in cofinite, ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (W : Weyl E h) (σ : Expectation E), score W σ t i < 1 + ε := by
  filter_upwards [(penalty_limit h t).eventually (gt_mem_nhds hε)] with i hi
  intro E _ _ W σ
  exact (score_bound W σ hh ht i).trans_lt (add_lt_add_left hi _)

section Limits

variable {ι : Type*} {l : Filter ι} {i : ι → Index}
variable {E : ι → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]

theorem penalty_high (h t : ℝ) (hi : Tendsto (fun n => K (i n)) l atTop) :
    Tendsto (fun n => 1 + penalty h t (i n)) l (𝓝 1) := by
  simpa only [zero_mul,add_zero] using
    ((radius_high t hi).mul_const (Real.sqrt (2/(π*|h|)))).const_add (1:ℝ)

/-- The state and Hilbert representation may both change with frequency. -/
theorem high_limsup [l.NeBot] (hh : h ≠ 0) (ht : 0 < t)
    (hi : Tendsto (fun n => K (i n)) l atTop)
    (W : ∀ n, Weyl (E n) h) (σ : ∀ n, Expectation (E n)) :
    limsup (fun n => score (W n) (σ n) t (i n)) l ≤ 1 := by
  have e := penalty_high h t hi
  refine (limsup_le_limsup (v:=fun n => 1 + penalty h t (i n))
    (Eventually.of_forall (fun n => score_bound (W n) (σ n) hh ht (i n)))
    (isCoboundedUnder_le_of_le l (x:=0) ?_) e.isBoundedUnder_le).trans_eq e.limsup_eq
  intro n
  exact add_nonneg ((σ n).probability (W n).q measurable_window).1
    ((σ n).probability (W n).p measurable_window).1

/-- The ceiling 1 is optimal over unrestricted preparations. -/
theorem high_sharp [∀ n, Nontrivial (E n)] (hh : h ≠ 0) (ht : 0 < t)
    (hi : Tendsto (fun n => K (i n)) l atTop) (W : ∀ n, Weyl (E n) h) :
    ∃ σ : ∀ n, Expectation (E n), Tendsto (fun n => score (W n) (σ n) t (i n)) l (𝓝 1) := by
  choose σ hσ using fun n => (W n).sharp hh (radius_pos ht (i n)) 0 0 (radius t (i n))
  exact ⟨σ,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (penalty_high h t hi)
    hσ (fun n => score_bound (W n) (σ n) hh ht (i n))⟩
end Limits

/-- Any two proposed probabilities for membership in the entire q and p charts
    are bounded by the corresponding single-coordinate marginals. -/
theorem full_windows (hh : h ≠ 0) (ht : 0 < t) (W : Index → Weyl H h) (σ : Expectation H)
    {a b : ℝ} (hq : ∀ i, a ≤ σ.read ((W i).q.cut (window 0 (radius t i))))
    (hp : ∀ i, b ≤ σ.read ((W i).p.cut (window 0 (radius t i)))) : a + b ≤ 1 := by
  letI : Infinite Index := Infinite.of_injective (HJ.Flow.DeSitter.Torus.indices.symm)
    HJ.Flow.DeSitter.Torus.indices.symm.injective
  have he : Tendsto (fun i => 1 + penalty h t i) cofinite (𝓝 1) := by
    simpa only [add_zero] using (penalty_limit h t).const_add 1
  exact ge_of_tendsto he (Eventually.of_forall (fun i =>
    (add_le_add (hq i) (hp i)).trans (score_bound (W i) σ hh ht i)))

#print axioms score_bound
#print axioms uniform
#print axioms high_limsup
#print axioms high_sharp
#print axioms full_windows
end ADM.Quantum.TorusAtlas.Uncertainty
