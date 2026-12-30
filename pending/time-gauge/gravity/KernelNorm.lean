import KernelNormCompletion
import KernelNormOutput

/-! # One sampled input Hilbert space for the whole family of ADM normals

For fixed Sampling μ, the space is independent of the split, lapse,
interaction and cosmological constant. The outputs belong to the original
sampled L². This is a two-space boundedness statement.
-/
noncomputable section
namespace ADM.Quantum.KernelNorm
open TorusSpace Wheeler MeasureTheory Filter HJ.Oscillation KernelTrace
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 920000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Sampling μ)

def quadratic : Quadratic Wave where
  q := cost s
  pos := cost_nonneg s
  scale := cost_smul s
  para := cost_para s

/-- Completion of polynomial waves with the integrated trace seminorm. -/
abbrev Space := (quadratic s).Space

def embed : Wave →ₗ[ℂ] Space s := (quadratic s).embed

theorem dense : DenseRange (embed s) := (quadratic s).dense

theorem embed_norm (p : Wave) : ‖embed s p‖^2 = cost s p :=
  (quadratic s).embed_norm p

theorem embed_eq (p q : Wave) : embed s p = embed s q ↔ cost s (p-q) = 0 := by
  rw [← sub_eq_zero, ← map_sub, ← embed_norm, sq_eq_zero_iff, norm_eq_zero]

private theorem forget_est (p : Wave) : ‖s.embed p‖ ≤ 1 * ‖embed s p‖ := by
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [embed_norm]
  exact embed_bound s p

/-- Discard the regular kernel and retain just the ordinary sampled wave. -/
def forget : Space s →L[ℂ] Lp ℂ 2 μ :=
  (quadratic s).extend s.embed 1 (forget_est s)

theorem forget_embed (p : Wave) : forget s (embed s p) = s.embed p :=
  (quadratic s).extend_embed _ _ (forget_est s) p

theorem forget_contraction : ‖forget s‖ ≤ 1 :=
  (forget s).opNorm_le_bound zero_le_one ((quadratic s).extend_bound _ _ (forget_est s))

variable (u : Interaction) (Λ : ℝ) (N : R)

private theorem split_est (d : Point) (p : Wave) :
    ‖output s u Λ N d p‖ ≤ Real.sqrt (factor s u Λ N) * ‖embed s p‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (factor_pos s u Λ N).le,embed_norm]
  exact output_bound s u Λ N d p

def split (d : Point) : Space s →L[ℂ] Lp ℂ 2 μ :=
  (quadratic s).extend (output s u Λ N d) (Real.sqrt (factor s u Λ N)) (split_est s u Λ N d)

theorem split_embed (d : Point) (p : Wave) :
    split s u Λ N d (embed s p) = output s u Λ N d p :=
  (quadratic s).extend_embed _ _ (split_est s u Λ N d) p

theorem split_ae (d : Point) (p : Wave) :
    ⇑(split s u Λ N d (embed s p)) =ᵐ[μ] fun w => splitNormal N (s.q w) u Λ d p := by
  rw [split_embed]
  exact output_ae s u Λ N d p

theorem split_bound (d : Point) : ‖split s u Λ N d‖ ≤ Real.sqrt (factor s u Λ N) :=
  (split s u Λ N d).opNorm_le_bound (Real.sqrt_nonneg _)
    ((quadratic s).extend_bound _ _ (split_est s u Λ N d))

theorem graph (d : Point) (x : Space s) :
    ‖forget s x‖^2 + ‖split s u Λ N d x‖^2 ≤ factor s u Λ N * ‖x‖^2 := by
  refine (dense s).induction_on x (isClosed_le
    (((forget s).continuous.norm.pow 2).add ((split s u Λ N d).continuous.norm.pow 2))
    (continuous_const.mul (continuous_norm.pow 2))) ?_
  intro p
  rw [forget_embed,split_embed,embed_norm]
  exact output_graph s u Λ N d p

/-- The unsplit action as a bounded map to the weaker sampled space. -/
def normal : Space s →L[ℂ] Lp ℂ 2 μ := split s u Λ N 0

theorem normal_embed (p : Wave) : normal s u Λ N (embed s p) = s.embed (H u Λ N p) := by
  rw [normal,split_embed,output_zero]

theorem normal_bound : ‖normal s u Λ N‖ ≤ Real.sqrt (factor s u Λ N) :=
  split_bound s u Λ N 0

theorem split_uniform {x : Space s} {f : ℕ → Space s} (h : Tendsto f atTop (𝓝 x)) :
    TendstoUniformly (fun n d => split s u Λ N d (f n)) (fun d => split s u Λ N d x) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  have e := (tendsto_iff_norm_sub_tendsto_zero.mp h).const_mul (Real.sqrt (factor s u Λ N))
  rw [mul_zero] at e
  filter_upwards [e.eventually (gt_mem_nhds hε)] with n hn
  intro d
  rw [dist_comm,dist_eq_norm,← map_sub]
  exact ((split s u Λ N d).le_of_opNorm_le (split_bound s u Λ N d) _).trans_lt hn

theorem split_continuous (x : Space s) : Continuous (fun d => split s u Λ N d x) := by
  obtain ⟨f,hf,h⟩ := mem_closure_iff_seq_limit.mp (dense s x)
  apply (split_uniform s u Λ N h).continuous
  refine Eventually.of_forall fun n => ?_
  obtain ⟨p,hp⟩ := hf n
  simp only [← hp,split_embed]
  exact continuous_output s u Λ N p

/-- Simultaneous variation of the split and the Hilbert input. -/
theorem joint : Continuous (fun p : Point × Space s => split s u Λ N p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have h := ((split_continuous s u Λ N p.2).continuousAt (x := p.1)).tendsto.comp
    (continuous_fst.continuousAt (x := p)).tendsto
  have t := (((continuous_snd.continuousAt (x := p)).tendsto.sub_const p.2).norm).const_mul
    (Real.sqrt (factor s u Λ N))
  simp only [sub_self,norm_zero,mul_zero] at t
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [t.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp h (ε/2) (half_pos hε)] with q hq hq'
  refine (dist_triangle _ (split s u Λ N q.1 p.2) _).trans_lt ?_
  rw [dist_eq_norm,← map_sub]
  exact (add_lt_add (((split s u Λ N q.1).le_of_opNorm_le
    (split_bound s u Λ N q.1) _).trans_lt hq) hq').trans_eq (add_halves ε)

theorem strong_limit {ι : Type*} {l : Filter ι} {d : ι → Point} {f : ι → Space s} {x : Space s}
    (hd : Tendsto d l (𝓝 0)) (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun n => split s u Λ N (d n) (f n)) l (𝓝 (normal s u Λ N x)) :=
by
  have h := ((joint s u Λ N).continuousAt (x := (0,x))).tendsto.comp (hd.prodMk_nhds hf)
  exact h

#print axioms dense
#print axioms embed_eq
#print axioms forget_contraction
#print axioms split_ae
#print axioms graph
#print axioms normal_embed
#print axioms normal_bound
#print axioms joint
#print axioms strong_limit
end ADM.Quantum.KernelNorm
