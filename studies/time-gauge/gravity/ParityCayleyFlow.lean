import ParityCayleyAddition

/-!
The strong limit of n equal rational steps is unitary and obeys the exact
additive group law. The parameter is scaled to give the Schrödinger sign.
-/
noncomputable section
namespace ParityCayley
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1250000
variable {A : LinearPMap ℂ E E} {P : E ≃ₗᵢ[ℂ] E}

namespace Data
variable [CompleteSpace E] (h : Data A P)

def raw (b : ℝ) (x : E) : E := (cauchySeq_tendsto_of_complete (h.cauchy b x)).choose

theorem raw_tendsto (b : ℝ) (x : E) :
    Tendsto (fun n => h.approximant b n x) atTop (𝓝 (h.raw b x)) :=
  (cauchySeq_tendsto_of_complete (h.cauchy b x)).choose_spec

def strong (b : ℝ) : E →ₗᵢ[ℂ] E where
  toFun := h.raw b
  map_add' x y := by
    have ht := h.raw_tendsto b (x+y)
    simp_rw [map_add] at ht
    exact tendsto_nhds_unique ht ((h.raw_tendsto b x).add (h.raw_tendsto b y))
  map_smul' c x := by
    have ht := h.raw_tendsto b (c • x)
    simp_rw [map_smul] at ht
    exact tendsto_nhds_unique ht ((h.raw_tendsto b x).const_smul c)
  norm_map' x := by
    have ht := (h.raw_tendsto b x).norm
    simp only [LinearIsometryEquiv.norm_map] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds

theorem strong_move (b : ℝ) {x : ℕ → E} {y : E} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => h.approximant b n (x n)) atTop (𝓝 (h.strong b y)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hx (ε/2) (half_pos hε),
    Metric.tendsto_nhds.mp (h.raw_tendsto b y) (ε/2) (half_pos hε)] with n hn ht
  apply (dist_triangle _ (h.approximant b n y) _).trans_lt
  rw [(h.approximant b n).isometry.dist_eq]
  exact add_halves ε ▸ add_lt_add hn ht

@[simp] theorem strong_zero (x : E) : h.strong 0 x = x := by
  have he (n : ℕ) : h.approximant 0 n x = x := by
    rw [h.approximant_apply, zero_div, h.cayley_zero]
    change id^[n] x = x
    simp
  have ht := h.raw_tendsto 0 x
  simp_rw [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem strong_add (a b : ℝ) (x : E) :
    h.strong a (h.strong b x) = h.strong (a+b) x := by
  refine congrFun (h.smoothTwice_dense.equalizer
    ((h.strong a).continuous.comp (h.strong b).continuous) (h.strong (a+b)).continuous ?_) x
  funext u
  obtain ⟨y, w, hxy, hyw⟩ := h.smoothTwice_graph u
  let v := h.smoothOnce (h.smoothOnce u)
  have ht := (h.strong_move a (h.raw_tendsto b v)).dist (h.raw_tendsto (a+b) v)
  apply dist_le_zero.mp
  apply le_of_tendsto_of_tendsto ht (tendsto_const_div_atTop_nhds_zero_nat
    ((2*a^2 + 2*b^2 + 4*|b| * |a| + 2*(a+b)^2) * ‖w‖))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact h.sum_bound a b hn hxy hyw

/-- Unitary time evolution with generator `−i h.op`. -/
def evolve (t : ℝ) : E ≃ₗᵢ[ℂ] E :=
  LinearIsometryEquiv.ofSurjective (h.strong (-t/2)) (by
    intro x
    exact ⟨h.strong (-(-t/2)) x, by rw [h.strong_add, add_neg_cancel, h.strong_zero]⟩)

theorem evolve_tendsto (t : ℝ) (x : E) :
    Tendsto (fun n : ℕ => (h.cayley (-t / (2*n)))^[n] x) atTop (𝓝 (h.evolve t x)) := by
  simpa only [h.approximant_apply, div_div] using h.raw_tendsto (-t/2) x

@[simp] theorem evolve_zero (x : E) : h.evolve 0 x = x := by
  change h.strong (-0/2) x = x
  rw [neg_zero, zero_div, h.strong_zero]

theorem evolve_add (s t : ℝ) (x : E) :
    h.evolve (s+t) x = h.evolve s (h.evolve t x) := by
  change h.strong (-(s+t)/2) x = h.strong (-s/2) (h.strong (-t/2) x)
  rw [h.strong_add, neg_add, add_div]

theorem evolve_neg (t : ℝ) : h.evolve (-t) = (h.evolve t).symm := by
  ext x
  apply (h.evolve t).injective
  rw [← h.evolve_add, add_neg_cancel, h.evolve_zero, LinearIsometryEquiv.apply_symm_apply]

theorem evolve_parity (t : ℝ) (x : E) : h.evolve t (P x) = P (h.evolve (-t) x) := by
  apply tendsto_nhds_unique (h.evolve_tendsto t (P x))
  apply (P.continuous.continuousAt.tendsto.comp (h.evolve_tendsto (-t) x)).congr'
  have he (b : ℝ) (n : ℕ) : P ((h.cayley (-b))^[n] x) = (h.cayley b)^[n] (P x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← h.cayley_parity, ih]
  filter_upwards with n
  simpa only [neg_div, neg_neg] using he (-t / (2*n)) n

theorem evolve_graph (t : ℝ) {x y : E} (hg : (x,y) ∈ h.op.graph) :
    (h.evolve t x, h.evolve t y) ∈ h.op.graph := by
  have hi (b : ℝ) (n : ℕ) : ((h.cayley b)^[n] x, (h.cayley b)^[n] y) ∈ h.op.graph := by
    induction n with
    | zero => exact hg
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact h.cayley_graph b ih
  have hc : IsClosed (h.op.graph : Set (E × E)) := h.selfAdjoint.isClosed
  exact hc.mem_of_tendsto ((h.evolve_tendsto t x).prodMk_nhds (h.evolve_tendsto t y))
    (Eventually.of_forall fun n => hi _ n)

end Data
#print axioms Data.evolve_tendsto
#print axioms Data.evolve_add
#print axioms Data.evolve_parity
#print axioms Data.evolve_graph
end ParityCayley
