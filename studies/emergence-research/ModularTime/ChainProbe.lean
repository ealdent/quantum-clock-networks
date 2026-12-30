import ModularTime.ChainTail

noncomputable section
namespace ModularTime.Harmonics
open Real Set MeasureTheory Filter Topology

variable {m n k p : ℕ} {f g : ℝ → ℝ}

/-- The finite even Fourier profile, with e the sign selecting a column. -/
def z (p n : ℕ) (e : ℝ) (k : ℕ) : ℝ :=
  if k < n+p then k else if k=n+p then e*(n-p:ℝ) else 0

def channel (p n : ℕ) (e : ℝ) (k : ℕ) : ℝ :=
  (z p n e (n-k+(k-n)) - e*z p n e (n+k))/2

def probe (p n : ℕ) (e : ℝ) (x : ℕ → ℝ) :=
  ∑ k ∈ Finset.range (2*n+p+1), x k * channel p n e k^2

theorem stop (w : 0 < p) (h : p < n) {e : ℝ} (s : e^2=1) : channel p n e p = 0 := by
  simp only [channel,z,Nat.sub_eq_zero_of_le h.le,add_zero,if_pos
    (show n-p < n+p by omega),lt_self_iff_false,↓reduceIte,Nat.cast_sub h.le]
  rw [← mul_assoc,← sq,s,one_mul,sub_self,zero_div]

theorem active (h : p < n) {e : ℝ} (s : e^2=1) (a : 0 < k) (b : k < p) :
    channel p n e k ≠ 0 := by
  have l : k ≤ n := by omega
  simp only [channel,z,Nat.sub_eq_zero_of_le l,add_zero,if_pos
    (show n-k < n+p by omega),if_pos (show n+k < n+p by omega),
    Nat.cast_sub l,Nat.cast_add]
  have q : 0 < (k:ℝ) := by positivity
  have y : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rcases sq_eq_one_iff.mp s with g|g <;> rw [g] <;> linarith

theorem inactive (p n : ℕ) (e : ℝ) (k : ℕ) (a : 2*n+p < k) :
    channel p n e k = 0 := by
  have b : ∀ u, n+p < u → z p n e u=0 := by
    intro u h
    rw [z,if_neg (by omega),if_neg (by omega)]
  rw [channel,b _ (by omega),b _ (by omega)]
  ring

theorem retained (h : p < n) (w : 0 < p) {e : ℝ} (s : e^2=1) :
    (z p n e (n-p)+e*z p n e (n+p))/2 = n-p := by
  rw [z,if_pos (by omega),z,if_neg (by omega),if_pos rfl,
    Nat.cast_sub h.le,← mul_assoc,← sq,s]
  ring

theorem exclude {x y : ℕ → ℝ} (ypos : ∀ k, 0 ≤ y k) (y0 : y 0 = 0)
    (x0 : ∀ k, k ≤ p → x k=0) (h : p < n) {e : ℝ} (s : e^2=1)
    (hi : ∀ k, p < k → x k=y k) (pr : probe p n e x=probe p n e y)
    (a : k < p) : y k=0 := by
  by_cases z : k = 0
  · rw [z,y0]
  let d := fun i => y i * channel p n e i^2 - x i * channel p n e i^2
  have u : ∀ i, 0 ≤ d i := by
    intro i
    unfold d
    rcases le_or_gt i p with b|b
    · rw [x0 _ b,zero_mul,sub_zero]
      exact mul_nonneg (ypos _) (sq_nonneg _)
    rw [hi _ b,sub_self]
  have t : d k ≤ ∑ i ∈ Finset.range (2*n+p+1), d i :=
    Finset.single_le_sum (fun i _ => u i) (Finset.mem_range.mpr (by omega))
  unfold d at t
  unfold probe at pr
  rw [Finset.sum_sub_distrib,pr,sub_self,x0 _ a.le,zero_mul,sub_zero] at t
  exact le_antisymm (nonpos_of_mul_nonpos_left t
    (sq_pos_of_ne_zero (active h s (by omega) a))) (ypos _)

end ModularTime.Harmonics

