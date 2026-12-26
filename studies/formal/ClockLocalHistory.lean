import Formal.ClockLocalWalk
import Formal.ClockOrderStatic

/-! A stationary comparison built entirely from edge terms. One fixed
weight ratio on every edge. Only idle links need to be added to sharpen
the approximation. Preparing the history remains an assumption. -/
noncomputable section
namespace ClockNetwork.LocalHistory
open Finset LocalWalk OrderBound LocalScore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (U : ℕ → E ≃ₗᵢ[ℂ] E) (x : E)

def state (j : ℕ) := (2:ℂ)^j • carry U x j

/-- Each two-site Gram term separately kills the history, including at
the boundary. Their sum therefore does too on every finite path. -/
theorem zero_link (j : ℕ) :
    OrderStatic.law (U j) 2 (state U x j, state U x (j+1)) = 0 := by
  rw [OrderStatic.kernel]
  simp [OrderStatic.history, state, carry, smul_smul, pow_succ', map_smul]

theorem idle (n : ℕ) (h : ∀ j, n ≤ j → U j = LinearIsometryEquiv.refl ℂ E) (k : ℕ) :
    carry U x (n+k) = carry U x n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, carry, h _ (Nat.le_add_right ..), ih]; rfl

def mass (n : ℕ) := ∑ j ∈ range n, (4:ℝ)^j
def sum (n : ℕ) (f : ℕ → ℝ) := ∑ j ∈ range n, (4:ℝ)^j * f j
def avg (n : ℕ) (f : ℕ → ℝ) := sum n f / mass n

theorem born (P : E →ₗ[ℂ] E) (hx : ‖x‖ = 1) (n : ℕ) :
    (∑ j ∈ range n, ‖P (state U x j)‖^2) / (∑ j ∈ range n, ‖state U x j‖^2) =
      avg n (fun j => ‖P (carry U x j)‖^2) := by
  have sq (j : ℕ) : ((2:ℝ)^j)^2 = 4^j := by rw [pow_right_comm]; norm_num
  simp [avg, sum, mass, state, norm_smul, carried, hx, mul_pow, sq]

theorem closed (n : ℕ) : 3 * mass n + 1 = (4:ℝ)^n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass, sum_range_succ, pow_succ]
    unfold mass at ih
    linarith

theorem positive {n : ℕ} (hn : 0 < n) : 0 < mass n := by
  have h : (1:ℝ) < 4^n := one_lt_pow₀ (by norm_num) hn.ne'
  linarith [closed n]

/-- n sites before the first completed output and m completed sites,
including the first one. -/
def pending (n m : ℕ) := mass n / mass (n+m)

theorem bound (n : ℕ) {m : ℕ} (hm : 0 < m) :
    0 ≤ pending n m ∧ pending n m ≤ 1/4^m := by
  have h : 0 < mass (n+m) := positive (by omega)
  have hn : 0 ≤ mass n := by unfold mass; positivity
  refine ⟨div_nonneg hn h.le, ?_⟩
  rw [pending, div_le_div_iff₀ h (by positivity)]
  have a := closed (n+m)
  rw [pow_add, ← closed n] at a
  nlinarith [one_lt_pow₀ (by norm_num : (1:ℝ) < 4) hm.ne']

theorem reduce {n m : ℕ} (hn : 0 < n) {f : ℕ → ℝ}
    (hf : ∀ k, f (n+k) = f n) :
    avg (n+m) f = mix (pending n m) (avg n f) (f n) := by
  have h : sum (n+m) f = sum n f + (mass (n+m) - mass n)*f n := by
    unfold sum mass
    rw [sum_range_add, sum_range_add, add_sub_cancel_left, Finset.sum_mul]
    simp_rw [hf]
  have a := positive hn
  have b : 0 < mass (n+m) := positive (by omega)
  rw [avg, h, mix, pending, avg]
  field_simp

theorem prefix_range {n : ℕ} (hn : 0 < n) {f : ℕ → ℝ} (hf : ∀ j, f j ∈ Set.Icc (0:ℝ) 1) :
    avg n f ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact div_nonneg (sum_nonneg fun j _ => mul_nonneg (by positivity) (hf j).1) (positive hn).le
  · rw [avg, div_le_iff₀ (positive hn), one_mul]
    exact sum_le_sum fun j _ => mul_le_of_le_one_right (by positivity) (hf j).2

theorem distance {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {f : ℕ → ℝ}
    (hf : ∀ j, f j ∈ Set.Icc (0:ℝ) 1) (same : ∀ k, f (n+k) = f n) :
    |avg (n+m) f - f n| ≤ 1/4^m := by
  rw [reduce hn same, mix, show pending n m * avg n f + (1-pending n m)*f n - f n =
    pending n m * (avg n f - f n) by ring, abs_mul, abs_of_nonneg (bound n hm).1]
  refine (mul_le_of_le_one_right (bound n hm).1 ?_).trans (bound n hm).2
  obtain ⟨a,b⟩ := prefix_range hn hf
  rw [abs_le]
  constructor <;> linarith [(hf n).1, (hf n).2]

theorem uniform {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, 0 < n → ∀ f : ℕ → ℝ,
      (∀ j, f j ∈ Set.Icc (0:ℝ) 1) → (∀ k, f (n+k) = f n) →
      |avg (n+m) f - f n| < ε := by
  obtain ⟨k,h⟩ := pow_unbounded_of_one_lt (1/ε) (by norm_num : (1:ℝ) < 4)
  refine ⟨k+1, by omega, fun n hn _ hf hs => (distance hn (by omega) hf hs).trans_lt ?_⟩
  rw [div_lt_iff₀ (by positivity), pow_succ]
  rw [div_lt_iff₀ he] at h
  linarith

/-- Just two extra idle links suffice for both score decisions. -/
theorem two_idle {a b : ℝ} (ha : a ≤ 2) (hb : 0 ≤ b) :
    mix (pending 14 3) a (total 0 (7/25) (24/25)) < 7/4 ∧
    7/4 < mix (pending 14 3) b (total 1 (7/25) (24/25)) := by
  obtain ⟨lo,hi⟩ := bound 14 (by decide : 0 < 3)
  exact early lo (hi.trans (by norm_num)) ha hb

/-- If the remote event at the end of two histories matches the two
commands, their unconditioned remote events differ too. A local edit
of a common state without further contact cannot prepare that pair. -/
theorem preparation_gap {f g : ℕ → ℝ}
    (hf : ∀ j, f j ∈ Set.Icc (0:ℝ) 1) (hg : ∀ j, g j ∈ Set.Icc (0:ℝ) 1)
    (sf : ∀ k, f (14+k) = f 14) (sg : ∀ k, g (14+k) = g 14)
    (lo : f 14 = LocalEdit.agreement (1/2)) (hi : g 14 = LocalEdit.agreement 1) :
    167/800 ≤ avg 17 g - avg 17 f := by
  have a := distance (by decide : 0 < 14) (by decide : 0 < 3) hf sf
  have b := distance (by decide : 0 < 14) (by decide : 0 < 3) hg sg
  norm_num [lo, hi, LocalEdit.law, abs_le] at a b
  linarith

end ClockNetwork.LocalHistory
