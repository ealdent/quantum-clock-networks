import Formal.ClockShape

/-!
The exact profile at phase cost r. A shifted Laplacian gives a
nonnegative symmetric kernel on the shapes. Its Perron vector
solves the local eigenvalue equation including the blank vertex.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

def adjacency (a b : Shape n) : ℝ := if move a b then 1 else 0
def degree (a : Shape n) := ∑ b, adjacency a b
def pin (r : ℝ) (a : Shape n) : ℝ := if a = start n then r else 0
def offset (n : ℕ) [NeZero n] [Fact (2 < n)] (r : ℝ) := Circle.multiplicity n + |r|
def stay (r : ℝ) (a : Shape n) := offset n r - (degree a + pin r a)

theorem edge_sym (a b : Shape n) : adjacency a b = adjacency b a :=
  if_congr ⟨reverse,reverse⟩ rfl rfl

theorem available (r : ℝ) (a : Shape n) : 0 ≤ stay r a := by
  have b : degree a ≤ ∑ _ : Shape n, (1:ℝ) :=
    sum_le_sum fun i _ => by unfold adjacency; split <;> norm_num
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one,size] at b
  have e : pin r a ≤ |r| := by unfold pin; split; exact le_abs_self r; exact abs_nonneg _
  exact sub_nonneg.mpr (add_le_add b e)

def transfer (n : ℕ) [NeZero n] [Fact (2 < n)] (r : ℝ) : Kernel (Shape n) where
  val a b := adjacency a b + if b = a then stay r a else 0
  symm a b := by
    rw [edge_sym a b]
    by_cases h : a = b
    · subst b; rfl
    rw [if_neg h,if_neg (Ne.symm h)]
  nn a b := add_nonneg (by unfold adjacency; split <;> norm_num)
    (by split; exact available ..; exact le_rfl)

variable (r : ℝ)

theorem connected : (transfer n r).Connected := by
  intro P h k
  apply reaches P h
  intro i j p m
  apply k i j p
  change 0 < adjacency i j + _
  rw [adjacency,if_pos m]
  split
  · exact add_pos_of_pos_of_nonneg zero_lt_one (available r i)
  exact add_pos_of_pos_of_nonneg zero_lt_one le_rfl

def profile (n : ℕ) [NeZero n] [Fact (2 < n)] (r : ℝ) := (transfer n r).vector
def rate (n : ℕ) [NeZero n] [Fact (2 < n)] (r : ℝ) := offset n r - (transfer n r).radius

theorem unit : ∑ a, (profile n r a)^2 = 1 := (transfer n r).unit

theorem positive (a : Shape n) : 0 < profile n r a :=
  (transfer n r).positive (connected r) a

def action (r : ℝ) (u : Shape n → ℝ) (a : Shape n) :=
  pin r a * u a + ∑ b, if move a b then u a - u b else 0

theorem operator (u : Shape n → ℝ) (a : Shape n) :
    (transfer n r).apply u a = offset n r * u a - action r u a := by
  have t (b : Shape n) : (if move a b then u a - u b else 0) =
      adjacency a b * u a - adjacency a b * u b := by unfold adjacency; split <;> simp
  change (∑ b, (adjacency a b + if b = a then stay r a else 0) * u b) = _
  simp only [add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,if_true,
    action,t,sum_sub_distrib,← sum_mul,stay,degree]
  ring

theorem profile_eq (a : Shape n) : action r (profile n r) a = rate n r * profile n r a := by
  have k : (transfer n r).apply (profile n r) a = (transfer n r).radius * profile n r a :=
    (transfer n r).eigen a
  rw [operator] at k
  rw [rate,sub_mul]
  linarith

theorem flux (u : Shape n → ℝ) :
    ∑ a, action r u a = r * u (start n) := by
  have z : ∑ a, ∑ b, (if move a b then u a - u b else 0) = 0 := by
    let f := fun a b => if move a b then u a - u b else 0
    have e (a b : Shape n) : f b a = -f a b := by
      by_cases h : move a b
      · simp [f,h,reverse h]
      simp [f,h,mt reverse h]
    have t : (∑ a, ∑ b, f a b) = -(∑ a, ∑ b, f a b) := by
      calc
        _ = ∑ a, ∑ b, f b a := sum_comm
        _ = ∑ a, ∑ b, -f a b := sum_congr rfl fun i _ => sum_congr rfl fun j _ => e i j
        _ = _ := by simp only [sum_neg_distrib]
    change (∑ a, ∑ b, f a b) = 0
    linarith
  simp only [action,pin,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,if_true,z,add_zero]

theorem sum_rule :
    rate n r * (∑ a, profile n r a) = r * profile n r (start n) := by
  simpa only [profile_eq,← mul_sum] using flux r (profile n r)

theorem profile_sum_pos : 0 < ∑ a, profile n r a :=
  sum_pos (fun _ _ => positive ..) univ_nonempty

theorem rate_pos (h : 0 < r) : 0 < rate n r :=
  pos_of_mul_pos_left (by rw [sum_rule]; exact mul_pos h (positive ..))
    (profile_sum_pos (n:=n) r).le

theorem at_least (h : 0 < r) (a : Shape n) :
    profile n r (start n) ≤ profile n r a := by
  obtain ⟨x,_,p⟩ := exists_min_image univ (profile n r) univ_nonempty
  have m (y) := p y (mem_univ _)
  have d : x = start n := by
    by_contra b
    have k := (profile_eq r x).symm
    rw [action,pin,if_neg b,zero_mul,zero_add] at k
    have u := mul_pos (rate_pos (n:=n) r h) (positive r x)
    rw [k] at u
    exact u.not_ge (sum_nonpos fun i _ => by split; exact sub_nonpos.mpr (m i); exact le_rfl)
  rw [← d]
  exact m a

theorem upper (h : 0 < r) : rate n r ≤ r / Circle.multiplicity n := by
  have k := sum_le_sum (s:=univ) fun i _ => at_least (n:=n) r h i
  rw [sum_const,card_univ,nsmul_eq_mul,size] at k
  have b := mul_le_mul_of_nonneg_left k (rate_pos (n:=n) r h).le
  rw [sum_rule,← mul_assoc] at b
  exact (le_div_iff₀ (multiplicity_pos _)).mpr
    (le_of_mul_le_mul_right b (positive ..))

end ClockNetwork.Resonance
