import GowdyProductEntryBase

/-! # Covariance of a local matrix entry

Only the unitary at the designated site changes the two labels. The
finite identity therefore passes to an arbitrary strong cutoff limit.
-/
noncomputable section
namespace ADM.Gowdy.Product
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 220000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem entry_finite (h : Vacuum H) (U : ℕ → Op H) (s : Finset ℕ) (n : ℕ) (hn : n ∈ s)
    (v w : H) (x : Space h) :
    entry h n v w (finite h s U x) =
      finite h s U (entry h n ((U n).symm v) ((U n).symm w) x) := by
  refine induction (P := fun y => entry h n v w (finite h s U y) =
    finite h s U (entry h n ((U n).symm v) ((U n).symm w) y)) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ (by simp) ?_ ?_
  · intro f
    rw [finite_ket,entry_ket,change_apply,if_pos hn,entry_ket,map_smul,
      (U n).symm.inner_map_eq_flip,LinearIsometryEquiv.symm_symm,
      slot_apply,slot_apply,finite_ket]
    congr 1
    apply congrArg ket
    apply Subtype.ext
    funext i
    by_cases hi : i = n <;> simp [fill,change_apply,hi,hn]
  · intro a b ha hb
    simp only [map_add,ha,hb]
  · intro c a ha
    simp only [map_smul,ha]

theorem entry_cov (h : Vacuum H) (U : ℕ → Op H) (P : Op (Space h))
    (ht : ∀ x, Tendsto (fun N => cutoff h U N x) atTop (𝓝 (P x)))
    (n : ℕ) (v w : H) (x : Space h) :
    entry h n v w (P x) = P (entry h n ((U n).symm v) ((U n).symm w) x) := by
  refine tendsto_nhds_unique (((entry h n v w).continuous.tendsto _).comp (ht x)) ?_
  refine (ht _).congr' ?_
  filter_upwards [eventually_gt_atTop n] with N hN
  exact (entry_finite h U (Finset.range N) n (Finset.mem_range.mpr hN) v w x).symm

theorem entry_sub (h : Vacuum H) (n : ℕ) (v w p q : H) (x : Space h) :
    entry h n v w x - entry h n p q x =
      entry h n (v-p) w x + entry h n p (w-q) x := by
  let A := entry h n v w - entry h n p q
  let B := entry h n (v-p) w + entry h n p (w-q)
  refine (embed_dense h).induction_on (p := fun y => A y = B y) x
    (isClosed_eq A.continuous B.continuous) ?_
  intro a
  rw [embed_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_smul,map_smul]
  congr 1
  simp only [A,B,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,entry_ket,
    map_sub,inner_sub_left,smul_sub,sub_smul]
  abel

#print axioms entry_finite
#print axioms entry_cov
#print axioms entry_sub

end ADM.Gowdy.Product
