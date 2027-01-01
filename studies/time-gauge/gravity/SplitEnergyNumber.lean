import SplitEnergyDiagonal

/-! # Partial number and its vacuum double commutator -/
noncomputable section
namespace ADM.SplitWick.Energy
open Grid Wave Filter Topology MvPolynomial
set_option maxHeartbeats 650000
variable {β κ : Type}

def double (U N : Op β κ) := U * (U * N - N * U) - (U * N - N * U) * U

theorem divided (U N : Op β κ) :
    (-Complex.I) • (U * ((-Complex.I) • (U * N - N * U)) -
      ((-Complex.I) • (U * N - N * U)) * U) = -double U N := by
  have he (c : ℂ) (V : Op β κ) : U * (c • V) - (c • V) * U = c • (U * V - V * U) := by
    rw [smul_sub,mul_smul_comm,smul_mul_assoc]
  rw [he,smul_smul,neg_mul_neg,Complex.I_mul_I,neg_one_smul]
  rfl

theorem gram_sub (u v w : Poly β κ) : gram u (v - w) = gram u v - gram u w := by
  rw [sub_eq_add_neg,←neg_one_smul ℂ w,gram_add_right,gram_smul_right,neg_one_mul,
    sub_eq_add_neg]

theorem double_value (U N : Op β κ)
    (hs : ∀ u w, gram (U u) w = gram u (U w))
    (hn : ∀ u w, gram (N u) w = gram u (N w)) (hz : N 1 = 0) :
    gram 1 (double U N 1) = -2 * gram (U 1) (N (U 1)) := by
  have he (u : Poly β κ) : gram 1 (N u) = 0 := by rw [←hn,hz]; simp [gram]
  have hz' : gram (1:Poly β κ) 0 = 0 := by simp
  simp only [double,LinearMap.sub_apply,Module.End.mul_apply,hz,map_zero,map_sub,gram_sub,he,hz']
  rw [←hs]
  ring

variable {A : ℕ → Op β κ} {B : Wave.Form β κ}

theorem double_escape (ha : Wave.Converges A B) (h : ¬BoundedColumn B 1)
    (hs : Symmetric A) (d : ℕ → Occ β κ → ℝ)
    (hd : ∀ j n, 0 ≤ d j n) (hz : ∀ j, d j 0 = 0)
    (hc : ∀ n, n ≠ 0 → ∀ᶠ j in atTop, 1 ≤ d j n) :
    Tendsto (fun j => (gram 1 (double (A j) (diagonal (d j)) 1)).re) atTop atBot := by
  refine ((excited_escape ha h d hd hc).const_mul_atTop_of_neg (show (-2:ℝ) < 0 by
    norm_num)).congr' ?_
  refine Eventually.of_forall fun j => ?_
  dsimp only
  rw [double_value _ _ (hs j) (diagonal_symm _) (diagonal_vacuum _ (hz j))]
  simp

/-- Even the projection off the vacuum detects the divergence. -/
theorem projection_escape (ha : Wave.Converges A B) (h : ¬BoundedColumn B 1)
    (hs : Symmetric A) [DecidableEq (Occ β κ)] :
    Tendsto (fun j => (gram 1 (double (A j)
      (diagonal fun n => if n = 0 then 0 else 1) 1)).re) atTop atBot :=
  double_escape ha h hs (fun _ n => if n = 0 then 0 else 1)
    (fun _ _ => by dsimp only; split <;> simp) (fun _ => by simp)
    (fun _ hn => Eventually.of_forall fun _ => by simp [hn])

variable [Fintype κ]

def count (T : Finset β) (n : Occ β κ) : ℝ := ∑ i : κ, ∑ k ∈ T, (n (k,i):ℝ)
def number (T : Finset β) : Op β κ := diagonal (count T)

theorem count_nonneg (T : Finset β) (n : Occ β κ) : 0 ≤ count T n :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem number_positive (T : Finset β) (y : Poly β κ) :
    0 ≤ (gram y (number T y)).re := by
  rw [number,cost]
  exact Finset.sum_nonneg fun n _ => mul_nonneg
    (mul_nonneg (weight_pos _).le (Complex.normSq_nonneg _)) (count_nonneg T n)

theorem eventual_count (T : ℕ → Finset β) (ht : ∀ k, ∀ᶠ j in atTop, k ∈ T j)
    (n : Occ β κ) (hn : n ≠ 0) : ∀ᶠ j in atTop, 1 ≤ count (T j) n := by
  obtain ⟨⟨k,i⟩,hk⟩ := Finsupp.support_nonempty_iff.mpr hn
  filter_upwards [ht k] with j hj
  have h₁ : 1 ≤ (n (k,i):ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)
  have h₂ : (n (k,i):ℝ) ≤ ∑ l ∈ T j, (n (l,i):ℝ) :=
    Finset.single_le_sum (f:=fun l => (n (l,i):ℝ)) (fun _ _ => Nat.cast_nonneg _) hj
  exact (h₁.trans h₂).trans (Finset.single_le_sum
    (f:=fun a => ∑ l ∈ T j, (n (l,a):ℝ))
    (fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i))

theorem number_escape (ha : Wave.Converges A B) (h : ¬BoundedColumn B 1)
    (hs : Symmetric A) (T : ℕ → Finset β) (ht : ∀ k, ∀ᶠ j in atTop, k ∈ T j) :
    Tendsto (fun j => (gram 1 (double (A j) (number (T j)) 1)).re) atTop atBot :=
  double_escape ha h hs (fun j => count (T j)) (fun _ => count_nonneg _)
    (fun _ => by simp [count]) (eventual_count T ht)

#print axioms double
#print axioms divided
#print axioms gram_sub
#print axioms double_value
#print axioms double_escape
#print axioms projection_escape
#print axioms count
#print axioms number
#print axioms count_nonneg
#print axioms number_positive
#print axioms eventual_count
#print axioms number_escape
end ADM.SplitWick.Energy
