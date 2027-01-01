import TorusSharpGraph

/-! # Strong convergence on the full closed core graph -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral)
open NormalField (Op)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

variable {L : Op D} {b : ℝ} {S : ℕ → ↥neutral →L[ℂ] ↥neutral}
  {x y : ↥neutral}

/-- Passing the later index to infinity on the core yields a common
graph norm estimate. For each fixed earlier index both sides are
continuous in the graph pair. -/
theorem uniform_graph_bound
    (hc : ∀ z : D, Tendsto (fun n => S n (j z)) atTop (𝓝 ((b:ℂ) • j (L z))))
    (hcomp : ∀ n m, n ≤ m → ∀ v, ‖S n v‖^2 ≤ 2 * (‖S m v‖^2 + ‖v‖^2))
    (hv : (x,y) ∈ graph L) (n : ℕ) :
    ‖S n x‖^2 ≤ 2 * (‖(b:ℂ) • y‖^2 + ‖x‖^2) := by
  have hclosed : IsClosed {p : ↥neutral × ↥neutral |
      ‖S n p.1‖^2 ≤ 2 * (‖(b:ℂ) • p.2‖^2 + ‖p.1‖^2)} :=
    isClosed_le (((S n).continuous.comp continuous_fst).norm.pow 2)
      (continuous_const.mul (((continuous_const.smul continuous_snd).norm.pow 2).add
        (continuous_fst.norm.pow 2)))
  rw [← SetLike.mem_coe,graph_coe] at hv
  change (x,y) ∈ {p : ↥neutral × ↥neutral |
      ‖S n p.1‖^2 ≤ 2 * (‖(b:ℂ) • p.2‖^2 + ‖p.1‖^2)}
  refine closure_minimal (s := Set.range fun z : D => (j z,j (L z))) ?_ hclosed hv
  rintro _ ⟨z,rfl⟩
  change ‖S n (j z)‖^2 ≤ 2 * (‖(b:ℂ) • j (L z)‖^2 + ‖j z‖^2)
  refine ge_of_tendsto ((((hc z).norm.pow 2).add_const (‖j z‖^2)).const_mul 2) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hcomp n m hm (j z)

private theorem approximate_pair (b : ℝ) (hv : (x,y) ∈ graph L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z : D, dist (j z) x < ε ∧ dist ((b:ℂ) • j (L z)) ((b:ℂ) • y) < ε := by
  obtain ⟨p,hp,ht⟩ := mem_closure_iff_seq_limit.mp
    (show (x,y) ∈ closure (Set.range fun z : D => (j z,j (L z))) from hv)
  have hx : Tendsto (fun n => (p n).1) atTop (𝓝 x) := (continuous_fst.tendsto _).comp ht
  have hy : Tendsto (fun n => (p n).2) atTop (𝓝 y) := (continuous_snd.tendsto _).comp ht
  have h : ∀ᶠ n : ℕ in atTop,
      dist (p n).1 x < ε ∧ dist ((b:ℂ) • (p n).2) ((b:ℂ) • y) < ε :=
    (Metric.tendsto_nhds.mp hx ε hε).and
      (Metric.tendsto_nhds.mp (hy.const_smul (b:ℂ)) ε hε)
  obtain ⟨n,hn,hn'⟩ := h.exists
  obtain ⟨z,hz⟩ := hp n
  rw [← hz] at hn hn'
  exact ⟨z,hn,hn'⟩

/-- No global bound on the operator norms or symmetry is required for
this direction. The comparison is uniform only in the graph norm. -/
theorem tendsto_of_graph
    (hc : ∀ z : D, Tendsto (fun n => S n (j z)) atTop (𝓝 ((b:ℂ) • j (L z))))
    (hcomp : ∀ n m, n ≤ m → ∀ v, ‖S n v‖^2 ≤ 2 * (‖S m v‖^2 + ‖v‖^2))
    (hv : (x,y) ∈ graph L) :
    Tendsto (fun n => S n x) atTop (𝓝 ((b:ℂ) • y)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε / 4 := by positivity
  obtain ⟨z,hx,hy⟩ := approximate_pair b hv hp
  filter_upwards [Metric.tendsto_nhds.mp (hc z) _ hp] with n hn
  have hd : dist (S n x) (S n (j z)) ≤ ε / 2 := by
    rw [dist_comm,dist_eq_norm,← map_sub]
    have hg : (j z - x,j (L z) - y) ∈ graph L := (graph L).sub_mem (graph_mem L z) hv
    have h := uniform_graph_bound hc hcomp hg n
    rw [smul_sub] at h
    rw [dist_eq_norm] at hx hy
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ε / 2)).mp
    linarith only [h,pow_le_pow_left₀ (norm_nonneg _) hx.le 2,
      pow_le_pow_left₀ (norm_nonneg _) hy.le 2]
  refine (dist_triangle4 _ (S n (j z)) ((b:ℂ) • j (L z)) _).trans_lt ?_
  linarith only [hd,hn,hy]

/-- Only self-adjointness of the approximants and maximality of the core
operator enter the converse. -/
theorem graph_of_tendsto
    (hb : b ≠ 0) (hm : Maximal L) (hS : ∀ n, IsSelfAdjoint (S n))
    (hc : ∀ z : D, Tendsto (fun n => S n (j z)) atTop (𝓝 ((b:ℂ) • j (L z))))
    (ht : Tendsto (fun n => S n x) atTop (𝓝 ((b:ℂ) • y))) : (x,y) ∈ graph L := by
  refine hm x y fun z => ?_
  have h₁ := (hc z).inner (𝕜 := ℂ) (tendsto_const_nhds (x := x))
  have h₂ := (tendsto_const_nhds (x := j z)).inner (𝕜 := ℂ) ht
  have he : ⟪(b:ℂ) • j (L z),x⟫_ℂ = ⟪j z,(b:ℂ) • y⟫_ℂ :=
    tendsto_nhds_unique h₁ (h₂.congr fun n => ((hS n).isSymmetric (j z) x).symm)
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hb) he

theorem graph_iff_tendsto
    (hb : b ≠ 0) (hm : Maximal L) (hS : ∀ n, IsSelfAdjoint (S n))
    (hc : ∀ z : D, Tendsto (fun n => S n (j z)) atTop (𝓝 ((b:ℂ) • j (L z))))
    (hcomp : ∀ n m, n ≤ m → ∀ v, ‖S n v‖^2 ≤ 2 * (‖S m v‖^2 + ‖v‖^2))
    (x y : ↥neutral) :
    (x,y) ∈ graph L ↔ Tendsto (fun n => S n x) atTop (𝓝 ((b:ℂ) • y)) :=
  ⟨tendsto_of_graph hc hcomp,graph_of_tendsto hb hm hS hc⟩

#print axioms uniform_graph_bound
#print axioms tendsto_of_graph
#print axioms graph_of_tendsto
#print axioms graph_iff_tendsto

end ADM.Quantum.Sharp.Free
