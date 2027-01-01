import SplitIIDBase

/-! # Exact one-site recursion for commuting weighted sums -/
noncomputable section
namespace ADM.Split.IID
open Finset
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι E : Type} [Ring E] [Algebra ℂ E]
variable {L : E →ₗ[ℂ] ℂ} {K : ι → E} {b : ι → ℂ} {V : ℂ} {B : ℕ → ℝ}
variable {T : Finset ι} {x : ι}

def total (K : ι → E) (b : ι → ℂ) (T : Finset ι) : E := ∑ y ∈ T, b y • K y

def moment (L : E →ₗ[ℂ] ℂ) (K : ι → E) (b : ι → ℂ) (T : Finset ι) (k : ℕ) : ℂ :=
  L (total K b T ^ k)

theorem moment_succ (L : E →ₗ[ℂ] ℂ) (K : ι → E) (b : ι → ℂ) (T : Finset ι) (k : ℕ) :
    moment L K b T (k+1) = ∑ x ∈ T, b x * L (K x * total K b T ^ k) := by
  rw [moment,pow_succ']
  unfold total
  rw [Finset.sum_mul,map_sum]
  simp only [smul_mul_assoc,map_smul,smul_eq_mul]

/-- The mixed moment with p copies of the chosen variable and q further
factors. Here T denotes the complement of x in the summation set. -/
def term (L : E →ₗ[ℂ] ℂ) (K : ι → E) (b : ι → ℂ) (T : Finset ι) (x : ι)
    (p q j : ℕ) : ℂ :=
  (q.choose j : ℂ) * (b x ^ j * (L (K x ^ (p+j)) * moment L K b T (q-j)))

def tail (L : E →ₗ[ℂ] ℂ) (K : ι → E) (b : ι → ℂ) (T : Finset ι) (x : ι)
    (p q r : ℕ) : ℂ :=
  ∑ j ∈ range (q+1-r), term L K b T x p q (r+j)

variable [DecidableEq ι]

theorem Row.expand (h : Row L K b V B) (hx : x ∈ T) (p q : ℕ) :
    L (K x ^ p * total K b T ^ q) =
      ∑ j ∈ range (q+1), term L K b (T.erase x) x p q j := by
  have hc : Commute (b x • K x) (total K b (T.erase x)) :=
    Commute.sum_right _ _ _ fun y _ => ((h.commute x y).smul_left _).smul_right _
  have ht : total K b T = b x • K x + total K b (T.erase x) :=
    (add_sum_erase T (fun i => b i • K i) hx).symm
  rw [ht,hc.add_pow,Finset.mul_sum,map_sum]
  apply sum_congr rfl
  intro j _
  have hf : L (K x ^ (p+j) * total K b (T.erase x) ^ (q-j)) =
      L (K x ^ (p+j)) * moment L K b (T.erase x) (q-j) :=
    h.factor x _ (notMem_erase _ _) _ _
  rw [←mul_assoc,←Nat.cast_comm,←nsmul_eq_mul,map_nsmul,nsmul_eq_mul,smul_pow,
    smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,←mul_assoc (K x ^ p),←pow_add,hf,term]

theorem Row.split_site (h : Row L K b V B) (hx : x ∈ T) (p q r : ℕ) (hr : r ≤ q+1) :
    L (K x ^ p * total K b T ^ q) =
      (∑ j ∈ range r, term L K b (T.erase x) x p q j) + tail L K b (T.erase x) x p q r := by
  rw [h.expand hx,tail,←sum_range_add,Nat.add_sub_of_le hr]

theorem Row.centered_tail (h : Row L K b V B) (hx : x ∈ T) (q : ℕ) :
    L (K x * total K b T ^ q) = tail L K b (T.erase x) x 1 q 1 := by
  simpa only [pow_one,sum_range_one,term,Nat.add_zero,h.centered,zero_mul,mul_zero,zero_add]
    using h.split_site hx 1 q 1 (by omega)

theorem Row.erase_diff (h : Row L K b V B) (hx : x ∈ T) (q : ℕ) :
    moment L K b T q - moment L K b (T.erase x) q = tail L K b (T.erase x) x 0 q 1 := by
  apply sub_eq_iff_eq_add'.mpr
  simpa only [moment,pow_zero,one_mul,sum_range_one,term,Nat.add_zero,Nat.sub_zero,h.unit,
    Nat.choose_zero_right,Nat.cast_one] using h.split_site hx 0 q 1 (by omega)

theorem Row.pair_term (h : Row L K b V B) (hx : x ∈ T) (k : ℕ) :
    L (K x * total K b T ^ (k+1)) = ((k:ℂ)+1) * V * b x * moment L K b (T.erase x) k +
      tail L K b (T.erase x) x 1 (k+1) 2 := by
  have he := h.split_site hx 1 (k+1) 2 (by omega)
  rw [pow_one,sum_range_succ,sum_range_one] at he
  simp only [term,Nat.add_zero,h.centered,zero_mul,mul_zero,zero_add,one_add_one_eq_two,
    h.variance,Nat.choose_one_right,Nat.cast_add,Nat.cast_one,pow_one,Nat.add_sub_cancel] at he
  rw [he]
  ring

#print axioms moment_succ
#print axioms Row.expand
#print axioms Row.split_site
#print axioms Row.centered_tail
#print axioms Row.erase_diff
#print axioms Row.pair_term
end ADM.Split.IID
