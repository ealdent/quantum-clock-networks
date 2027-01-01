import LatticeTTBasis

/-! # The normalized vector and tensor projectors in a real Fourier direction -/
noncomputable section
namespace ADM.Slice.Tidal.Projector
open Quantum
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000
variable {k : Vec ℝ} {A B : Tensor ℝ}


/-- Euclidean length squared, independent of the norm instance on functions. -/
def sq (k : Vec ℝ) : ℝ := ∑ i, k i ^ 2

theorem sq_pos (hk : k ≠ 0) : 0 < sq k := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

def P (k : Vec ℝ) : Tensor ℝ :=
  fun i j => delta i j - k i * k j / sq k

def piTT (k : Vec ℝ) (i j : I) : Tensor ℝ :=
  fun m n => (P k i m * P k j n + P k i n * P k j m - P k i j * P k m n) / 2

def TT (k : Vec ℝ) (A : Tensor ℝ) : Prop :=
  Sym A ∧ diag A = 0 ∧ ∀ j, ∑ i, k i * A i j = 0

theorem TT.scale (h : TT k A) (c : ℝ) : TT k (c • A) := by
  refine ⟨fun i j => ?_,?_,fun j => ?_⟩
  · simp only [Pi.smul_apply,h.1 i j]
  · simp only [diag,Pi.smul_apply,← Finset.smul_sum]
    rw [show ∑ i, A i i = 0 from h.2.1,smul_zero]
  · simp only [Pi.smul_apply,mul_smul_comm,← Finset.smul_sum,h.2.2,smul_zero]

theorem TT.sub (ha : TT k A) (hb : TT k B) : TT k (A-B) := by
  refine ⟨fun i j => ?_,?_,fun j => ?_⟩
  · simp only [Pi.sub_apply,ha.1 i j,hb.1 i j]
  · simp only [diag,Pi.sub_apply,Finset.sum_sub_distrib]
    rw [show (∑ i, A i i) = 0 from ha.2.1,show (∑ i, B i i) = 0 from hb.2.1,sub_zero]
  · simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,ha.2.2,hb.2.2,sub_zero]

theorem P_sym (k : Vec ℝ) : Sym (P k) := by
  intro i j
  rw [P,P,delta_sym i j,mul_comm]

theorem P_apply (k v : Vec ℝ) (i : I) :
    (∑ j, P k i j * v j) = v i - (k i / sq k) * ∑ j, k j * v j := by
  have h (j : I) : P k i j * v j =
      delta i j * v j - k i / sq k * (k j * v j) := by unfold P; ring
  simp only [h,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp [delta]

theorem P_transverse (hk : k ≠ 0) (i : I) : ∑ j, k j * P k i j = 0 := by
  have h : ∑ j, k j * k j = sq k := by simp [sq,pow_two]
  simp only [mul_comm (k _) (P k i _)]
  rw [P_apply,h,div_mul_cancel₀ _ (sq_pos hk).ne',sub_self]

theorem P_idem (hk : k ≠ 0) (i j : I) :
    ∑ m, P k i m * P k j m = P k i j := by
  rw [P_apply,P_transverse hk,mul_zero,sub_zero,P_sym k j i]

theorem P_trace (hk : k ≠ 0) : diag (P k) = 2 := by
  have h : ∑ j, k j * k j = sq k := by simp [sq,pow_two]
  simp only [diag,P,Finset.sum_sub_distrib,← Finset.sum_div,h,div_self (sq_pos hk).ne']
  norm_num [delta,Fin.sum_univ_three]

theorem piTT_tt (hk : k ≠ 0) (i j : I) : TT k (piTT k i j) := by
  refine ⟨fun m n => ?_,?_,fun n => ?_⟩
  · unfold piTT
    rw [P_sym k n m,add_comm]
  · unfold piTT diag
    simp only [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum,P_idem hk]
    rw [show (∑ m, P k m m) = 2 from P_trace hk]
    ring
  · have h (m : I) : k m * piTT k i j m n =
        (k m * P k i m * P k j n + P k i n * (k m * P k j m) -
          P k i j * (k m * P k n m))/2 := by
      rw [piTT,P_sym k m n]
      ring
    simp only [h,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum,← Finset.sum_mul,P_transverse hk]
    ring

theorem piTT_trace (hk : k ≠ 0) : ∑ i, ∑ j, piTT k i j i j = 2 := by
  have h (i j : I) : piTT k i j i j = P k i i * P k j j / 2 := by
    rw [piTT,P_sym k j i]
    ring
  have ht : (∑ i, P k i i) = 2 := P_trace hk
  simp only [h,← Finset.sum_div,← Finset.mul_sum,← Finset.sum_mul,ht]
  norm_num

#print axioms P_idem
#print axioms piTT_tt
#print axioms piTT_trace
end ADM.Slice.Tidal.Projector
