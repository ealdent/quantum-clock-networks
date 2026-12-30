import LatticeAtlasFinite

/-! # A weaker Banach norm for removing finite-mode cutoffs
Four polynomial powers of spare Fourier decay make the passage to the
weaker ball compact. The original sup norm does not have finite support dense. -/
noncomputable section
namespace ADM.Quantum.LatticeAtlas
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open LatticeChart
open scoped ContDiff
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open TensorForm (Index K vector amplitude)
open LatticeTT (pol)
variable {s c t : ℝ} {d : State}

open HJ.Flow.DeSitter.Torus (indices indices_freq)

def loss (i : Index) := K i ^ 4

theorem loss_one (i : Index) : 1 ≤ loss i := one_le_pow₀ (TensorForm.K_ge_one i)

theorem loss_pos (i : Index) : 0 < loss i := zero_lt_one.trans_le (loss_one i)

theorem reciprocal_sum : Summable (fun i : Index => 1 / loss i) := by
  have t := indices.summable_iff.mpr HJ.Flow.DeSitter.fourth_sum
  simpa only [Function.comp_def,indices_freq,loss] using t

theorem lighter_bound (x : Sequence) (i : Index) : ‖x i / loss i‖ ≤ ‖x‖ := by
  rw [norm_div,Real.norm_eq_abs (loss i),abs_of_pos (loss_pos i)]
  exact (div_le_self (norm_nonneg _) (loss_one i)).trans (x.norm_coe_le_norm i)

def lighter (x : Sequence) : Sequence :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete _ _ (lighter_bound x)

theorem lighter_apply (x : Sequence) (i : Index) : lighter x i = x i / loss i := rfl

theorem lighter_norm (x : Sequence) : ‖lighter x‖ ≤ ‖x‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr (lighter_bound x)

def soften (d : State) : State := (d.1,lighter d.2.1,lighter d.2.2)

theorem Ball.soften {b : ℝ} (hd : Ball s t d) (h : t ≤ b) :
    Ball s b (soften d) :=
  ⟨hd.radius.trans_le h,hd.scale.trans_le h,(lighter_norm d.2.1).trans_lt (hd.x.trans_le h),
    (lighter_norm d.2.2).trans_lt (hd.p.trans_le h)⟩

def truncated (S : Finset Site) (x : Sequence) : Coord S :=
  fun i b => coefficient x (idx i.val b)

def trim (S : Finset Site) (x : Sequence) : Sequence := toSequence S (truncated S x)

def site (i : Index) : Site := (i.1,i.2.1)

theorem trim_apply (S : Finset Site) (x : Sequence) (i : Index) :
    trim S x i = if site i ∈ S then x i else 0 := by
  rw [trim,toSequence_at]
  by_cases h : site i ∈ S
  · rw [if_pos h,show extend (truncated S x) i = coefficient x i from
      extend_at (truncated S x) (site i) h i.2.2,coefficient,
      mul_div_cancel_left₀ _ (envelope_pos i).ne']
  · rw [if_neg h]
    simp [extend,show (i.1,i.2.1) ∉ S from h]

theorem trim_norm (S : Finset Site) (x : Sequence) : ‖trim S x‖ ≤ ‖x‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro i
  rw [trim_apply]
  split
  · exact x.norm_coe_le_norm i
  · rw [norm_zero]; exact norm_nonneg _

def cutoff (S : Finset Site) (d : State) : State := (d.1,trim S d.2.1,trim S d.2.2)

theorem cutoff_finite (S : Finset Site) (d : State) :
    cutoff S d = includeFinite S (d.1,truncated S d.2.1,truncated S d.2.2) := rfl

theorem Ball.cutoff (hd : Ball s t d) (S : Finset Site) : Ball s t (cutoff S d) :=
  ⟨hd.radius,hd.scale,(trim_norm _ _).trans_lt hd.x,(trim_norm _ _).trans_lt hd.p⟩

theorem trim_limit (x : Sequence) :
    Tendsto (fun S => lighter (trim S x)) atTop (𝓝 (lighter x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have e := reciprocal_sum.tendsto_cofinite_zero.const_mul ‖x‖
  rw [mul_zero] at e
  have m := eventually_cofinite.mp (e.eventually (gt_mem_nhds (half_pos hε)))
  refine eventually_atTop.mpr ⟨m.toFinset.image site,fun S hS => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr ?_)
    (half_lt_self hε)
  intro i
  rw [BoundedContinuousFunction.sub_apply,lighter_apply,lighter_apply,trim_apply]
  split
  · rw [sub_self,norm_zero]
    exact (half_pos hε).le
  · rename_i hi
    have h : ‖x‖ * (1 / loss i) < ε / 2 := by
      by_contra e
      exact hi (hS (Finset.mem_image_of_mem site (m.mem_toFinset.mpr e)))
    rw [zero_div,zero_sub,norm_neg,norm_div,Real.norm_eq_abs (loss i),
      abs_of_pos (loss_pos i)]
    rw [← mul_div_assoc,mul_one] at h
    exact (div_le_div_of_nonneg_right (x.norm_coe_le_norm i) (loss_pos i).le).trans h.le

theorem cutoff_limit (d : State) :
    Tendsto (fun S => soften (cutoff S d)) atTop (𝓝 (soften d)) :=
  tendsto_const_nhds.prodMk_nhds ((trim_limit _).prodMk_nhds (trim_limit _))

#print axioms cutoff_finite
#print axioms cutoff_limit
end ADM.Quantum.LatticeAtlas
