import GowdyProductLocal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Necessity for any unitary implementing every one-site conjugation

A putative image of the vacuum must be fixed by reflections about the
transformed vacuum at each site. Its overlap with at least one word is
nonzero. Successively replacing the untouched tail entries then forces
summability of the absolute-overlap deficits, independently of phases. -/
noncomputable section
namespace ADM.Gowdy.Product
open Set Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Implements (h : Vacuum H) (U : ℕ → Op H) (R : Op (Space h)) : Prop :=
  ∀ i (W W' : Op H), (∀ v, U i (W v) = W' (U i v)) →
    ∀ x, R (site h i W x) = site h i W' (R x)

def absDeficit (h : Vacuum H) (U : ℕ → Op H) (i : ℕ) :=
  1 - ‖⟪U i h.val,h.val⟫_ℂ‖

private theorem sum_from_recurrence (a b : ℕ → ℝ) {N : ℕ} {C : ℝ} (hp : 0 < a N)
    (ha : ∀ n, 0 ≤ a n) (hc : ∀ n, a n ≤ C) (hb : ∀ n, b n ≤ 1)
    (he : ∀ n ≥ N, a n = b n * a (n+1)) : Summable (fun n => 1 - b n) := by
  have hm (n : ℕ) (hn : N ≤ n) : a N ≤ a n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ih.trans ((he n hn).trans_le
        (mul_le_of_le_one_left (ha _) (hb _)))
  have hs (n : ℕ) (hn : N ≤ n) :
      (∑ i ∈ Finset.Ico N n, (1-b i)) * a N ≤ a n - a N := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn]
      have hstep := mul_le_mul_of_nonneg_left (hm (n+1) (Nat.le_succ_of_le hn))
        (sub_nonneg.mpr (hb n))
      linarith only [ih,hstep,he n hn]
  have hd (i : ℕ) : 0 ≤ 1 - b i := sub_nonneg.mpr (hb i)
  apply summable_of_sum_range_le (c := (∑ i ∈ Finset.range N, (1-b i)) + C / a N) hd
  intro n
  rcases le_total N n with hn|hn
  · rw [← Finset.sum_range_add_sum_Ico _ hn]
    exact add_le_add le_rfl ((le_div_iff₀ hp).mpr
      ((hs n hn).trans ((sub_le_self _ hp.le).trans (hc n))))
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      (fun i _ _ => hd i)).trans (le_add_of_nonneg_right
        (div_nonneg ((ha n).trans (hc n)) hp.le))

variable {h : Vacuum H} {U : ℕ → Op H} {R : Op (Space h)}

theorem Implements.fixed (hr : Implements h U R) (i : ℕ) :
    site h i (mirror (U i h.val)) (R (ket (reference h))) = R (ket (reference h)) := by
  rw [← hr i (mirror h.val) (mirror (U i h.val)) (mirror_intertwines h (U i)),mirror_fixes]

theorem Implements.step (hr : Implements h U R) (i : ℕ) (f : Word h) (hf : f.val i = h.val) :
    ‖⟪R (ket (reference h)),ket f⟫_ℂ‖ =
      ‖⟪U i h.val,h.val⟫_ℂ‖ * ‖⟪R (ket (reference h)),site h i (U i) (ket f)⟫_ℂ‖ := by
  have he := (site h i (mirror (U i h.val))).inner_map_map (R (ket (reference h))) (ket f)
  rw [hr.fixed, mirror_site h (U i) i f hf, inner_sub_right, inner_smul_right] at he
  have he' : ⟪R (ket (reference h)),ket f⟫_ℂ =
      ⟪U i h.val,h.val⟫_ℂ * ⟪R (ket (reference h)),site h i (U i) (ket f)⟫_ℂ := by
    linear_combination -(1/2:ℂ) * he
  rw [he',norm_mul]

private theorem insert_tail (h : Vacuum H) (U : ℕ → Op H) (f : Word h)
    {N n : ℕ} (hn : N ≤ n) :
    site h n (U n) (ket (change (Finset.Ico N n) U f)) =
      ket (change (Finset.Ico N (n+1)) U f) := by
  rw [site_ket,← Finset.insert_Ico_right_eq_Ico_add_one hn]
  apply congrArg ket
  apply Subtype.ext
  funext i
  by_cases hi : i = n
  · subst i
    simp [change_apply]
  · simp [change_apply,hi]

theorem Implements.necessary (hr : Implements h U R) : Summable (absDeficit h U) := by
  let y := R (ket (reference h))
  have hy : ‖y‖ = 1 := (R.norm_map _).trans (reference_norm h)
  have hv : ∃ f : Word h, ⟪y,ket f⟫_ℂ ≠ 0 := by
    by_contra! he
    have hz : y = 0 := by
      apply ext_ket
      intro f
      rw [← inner_conj_symm,he,map_zero,inner_zero_right]
    rw [hz,norm_zero] at hy
    exact zero_ne_one hy
  obtain ⟨f,hf⟩ := hv
  let N := level f
  let v := fun n => change (Finset.Ico N n) U f
  let a := fun n => ‖⟪y,ket (v n)⟫_ℂ‖
  let b := fun i => ‖⟪U i h.val,h.val⟫_ℂ‖
  have he : v N = f := by
    apply Subtype.ext
    funext i
    simp [v,change_apply]
  have hp : 0 < a N := by
    unfold a
    rw [he]
    exact norm_pos_iff.mpr hf
  refine sum_from_recurrence a b (C := ‖ket f‖) hp (fun _ => norm_nonneg _) ?_ ?_ ?_
  · intro n
    have hn : ‖ket (v n)‖ = ‖ket f‖ := by
      rw [show ket (v n) = _ from (finite_ket h (Finset.Ico N n) U f).symm]
      exact (finite _ _ _).norm_map _
    exact (norm_inner_le_norm y (ket (v n))).trans (by rw [hy,hn,one_mul])
  · intro i
    exact (norm_inner_le_norm (U i h.val) h.val).trans
      (by rw [(U i).norm_map,h.property,one_mul])
  · intro n hn
    have hg : (v n).val n = h.val := by
      rw [show (v n).val n = _ from change_apply _ _ _ _,if_neg Finset.right_notMem_Ico]
      exact after_level f n hn
    have hx := hr.step n (v n) hg
    rw [show site h n (U n) (ket (v n)) = ket (v (n+1)) from insert_tail h U f hn] at hx
    exact hx

#print axioms Implements.fixed
#print axioms Implements.step
#print axioms Implements.necessary
end ADM.Gowdy.Product
