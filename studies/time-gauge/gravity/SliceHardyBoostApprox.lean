import SliceHardyBoostProject

/-! Strong intertwining on common boosted inputs and its algebraic closure. -/
noncomputable section
namespace ADM.Slice.Hardy
open MeasureTheory Filter Shift
open scoped Topology InnerProductSpace InnerProduct
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

/-- The two operators agree asymptotically on lifted inputs. Strong
convergence is tested on each fixed full-space input. -/
def Approx (B : Pair.Op Space) (A : Pair.Op H) : Prop :=
  ∀ x : H, Tendsto (fun n => ‖B (lift n x) - lift n (A x)‖) atTop (𝓝 0)

variable {A A' : Pair.Op H} {B B' : Pair.Op Space} {f : ℝ → ℂ}

theorem lift_intertwines (ha : ∀ ψ : H, ⇑(A ψ) =ᵐ[volume] fun r => f r * ψ r) (x : H) :
    Tendsto (fun n => ‖compress embed A (lift n x) - lift n (A x)‖) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => embed (lift n x) - Gowdy.Weyl.W 0 (n:ℝ) x) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (lift_error x)
  let F := (embed.toContinuousLinearMap†).comp A
  have hf := (F.continuous.tendsto 0).comp ht
  rw [map_zero] at hf
  refine tendsto_zero_iff_norm_tendsto_zero.mp (hf.congr fun n => ?_)
  simp only [F,Function.comp_apply,ContinuousLinearMap.comp_apply,map_sub,boost_commute ha,
    compress_apply,lift_eq_adjoint]

theorem approx_compress (ha : ∀ ψ : H, ⇑(A ψ) =ᵐ[volume] fun r => f r * ψ r) :
    Approx (compress embed A) A := lift_intertwines ha

theorem Approx.strong (h : Approx B A) (x : H) :
    Tendsto (fun n => B (lift n x) - lift n (A x)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (h x)

theorem Approx.one : Approx 1 1 := by
  intro x
  simp

theorem Approx.zero : Approx 0 0 := by
  intro x
  simp [lift_eq_adjoint]

theorem Approx.add (h : Approx B A) (k : Approx B' A') : Approx (B+B') (A+A') := by
  intro x
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  have ht := (h.strong x).add (k.strong x)
  rw [add_zero] at ht
  exact ht.congr fun n => by rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    lift_add,add_sub_add_comm]

theorem Approx.sub (h : Approx B A) (k : Approx B' A') : Approx (B-B') (A-A') := by
  intro x
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  have ht := (h.strong x).sub (k.strong x)
  rw [sub_zero] at ht
  exact ht.congr fun n => by rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
    lift_sub,sub_sub_sub_comm]

theorem Approx.smul (h : Approx B A) (c : ℂ) : Approx (c • B) (c • A) := by
  intro x
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  have ht := (h.strong x).const_smul c
  rw [smul_zero] at ht
  exact ht.congr fun n => by rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    lift_smul,smul_sub]

theorem Approx.mul (h : Approx B A) (k : Approx B' A') : Approx (B*B') (A*A') := by
  intro x
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  have ht := ((B.continuous.tendsto 0).comp (k.strong x)).add (h.strong (A' x))
  rw [map_zero,add_zero] at ht
  exact ht.congr fun n => by
    rw [Function.comp_apply,map_sub,sub_add_sub_cancel,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply]

theorem Approx.pow (h : Approx B A) (m : ℕ) : Approx (B^m) (A^m) := by
  induction m with
  | zero => simpa using Approx.one
  | succ m ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem Approx.norm_tendsto (h : Approx B A) (x : H) :
    Tendsto (fun n => ‖B (lift n x)‖) atTop (𝓝 ‖A x‖) := by
  have ht := lift_norm (A x)
  have he : Tendsto (fun n => ‖B (lift n x)‖ - ‖lift n (A x)‖) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => by rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le _ _) (h x)
  simpa only [sub_add_cancel,zero_add] using he.add ht

/-- A compression formula cannot hide a nonzero full-space operator by
cancellation of its positive-frequency realizations. -/
theorem Approx.norm_le (h : Approx B A) : ‖A‖ ≤ ‖B‖ := by
  apply A.opNorm_le_bound (norm_nonneg B)
  intro x
  exact le_of_tendsto_of_tendsto' (h.norm_tendsto x) ((lift_norm x).const_mul ‖B‖)
    (fun n => B.le_opNorm _)

theorem Approx.unique (h : Approx B A) (k : Approx B A') : A = A' := by
  have hd := (h.sub k).norm_le
  rw [sub_self,norm_zero] at hd
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hd)

theorem Approx.sum {ι : Type*} {G : ι → Pair.Op Space} {F : ι → Pair.Op H}
    (I : Finset ι) (hg : ∀ i ∈ I, Approx (G i) (F i)) :
    Approx (∑ i ∈ I, G i) (∑ i ∈ I, F i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Approx.zero
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)))

/-- Compression retains the norm of each bounded multiplication operator. -/
theorem norm_compress (ha : ∀ ψ : H, ⇑(A ψ) =ᵐ[volume] fun r => f r * ψ r) :
    ‖compress embed A‖ = ‖A‖ := by
  refine le_antisymm ?_ (approx_compress ha).norm_le
  apply (compress embed A).opNorm_le_bound (norm_nonneg A)
  intro v
  rw [compress_apply]
  refine ((embed.toContinuousLinearMap†).le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  refine (mul_le_of_le_one_left (norm_nonneg _) embed.norm_toContinuousLinearMap_le).trans ?_
  simpa only [embed.norm_map] using A.le_opNorm (embed v)

#print axioms Approx.sum
#print axioms norm_compress
#print axioms lift_intertwines
#print axioms Approx.add
#print axioms Approx.sub
#print axioms Approx.smul
#print axioms Approx.mul
#print axioms Approx.pow
#print axioms Approx.norm_le
#print axioms Approx.unique

end ADM.Slice.Hardy
