import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Real Set Finset
namespace TickGuess

/-- N = n+1 sections. F i k is the probability that the decoder
    selects one of the first k labels on state i. -/
theorem chain (F : ℕ → ℕ → ℝ) (n : ℕ) (z : F 0 0 = 0) :
    (∑ i ∈ range (n+1), (F i (i+1) - F i i)) =
      F n (n+1) + ∑ i ∈ range n, (F i (i+1) - F (i+1) (i+1)) := by
  induction n with
  | zero => simp [z]
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ]
    ring

/-- Complementary projections give probabilities a,b and root
    products c=√(ab), d=√((1-a)(1-b)). -/
theorem twoBins (a b c d : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hc : c^2 = a*b) (hd : d^2 = (1-a)*(1-b)) :
    (a-b)^2 + (c+d)^2 ≤ 1 := by
  have h : (c*d)^2 = (a*(1-a))*(b*(1-b)) := by
    rw [mul_pow,hc,hd]
    ring
  have k : 0 ≤ a*(1-a)+b*(1-b) →
      2*(c*d) ≤ a*(1-a)+b*(1-b) := by
    intro ha
    have f : (2*c*d)^2 ≤ (a*(1-a)+b*(1-b))^2 := by
      nlinarith only [h,sq_nonneg (a*(1-a)-b*(1-b))]
    nlinarith
  by_cases p : 0 ≤ a*(1-a)+b*(1-b)
  · nlinarith [k p]
  · -- We only use this theorem for probabilities.
    nlinarith [ha.1,ha.2,hb.1,hb.2]

theorem cut (a b c d θ : ℝ) (angles : θ ∈ Icc (0:ℝ) (π/2))
    (close : cos θ ≤ c+d) (squares : (a-b)^2+(c+d)^2 ≤ 1) :
    a-b ≤ sin θ := by
  have h := cos_nonneg_of_mem_Icc (show θ ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [angles.1,pi_pos],angles.2⟩)
  have t := sin_nonneg_of_mem_Icc (show θ ∈ Icc (0:ℝ) π from
    ⟨angles.1, by linarith [angles.2,pi_pos]⟩)
  nlinarith [sin_sq_add_cos_sq θ]

theorem total (n : ℕ) (hn : 0 < n) (θ : ℕ → ℝ)
    (ang : ∀ i ∈ range n, θ i ∈ Icc (0:ℝ) (π/2)) :
    (∑ i ∈ range n, sin (θ i)) ≤ n * sin ((∑ i ∈ range n, θ i)/n) := by
  have p : 0 < (n:ℝ) := by positivity
  have h : ∑ _i ∈ range n, (n:ℝ)⁻¹ = 1 := by
    simp [p.ne']
  have t := strictConcaveOn_sin_Icc.concaveOn.le_map_sum
    (p:=θ) (fun _ _ => inv_nonneg.mpr p.le) h
    (fun i hi => ⟨(ang i hi).1,by linarith [(ang i hi).2,pi_pos]⟩)
  simp only [smul_eq_mul,← mul_sum] at t
  rw [inv_mul_eq_div, inv_mul_eq_div] at t
  rw [mul_comm,← div_le_iff₀ p]
  exact t

theorem sharp (F : ℕ → ℕ → ℝ) (n : ℕ) (hn : 0 < n) (θ : ℕ → ℝ) (L : ℝ)
    (z : F 0 0 = 0) (last : F n (n+1) = 1)
    (ang : ∀ i ∈ range n, θ i ∈ Icc (0:ℝ) (π/2))
    (each : ∀ i ∈ range n, F i (i+1)-F (i+1) (i+1) ≤ sin (θ i))
    (budget : ∑ i ∈ range n, θ i ≤ L) :
    (∑ i ∈ range (n+1), (F i (i+1)-F i i)) ≤
      1 + n*sin (min (π/2) (L/n)) := by
  rw [chain F n z,last]
  have p : 0 < (n:ℝ) := by positivity
  have a : 0 ≤ ∑ i ∈ range n, θ i := sum_nonneg (fun i hi => (ang i hi).1)
  have b : ∑ i ∈ range n, θ i ≤ ↑n * (π/2) := by
    simpa using sum_le_sum (s:=range n) (fun i hi => (ang i hi).2)
  have c := sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ (∑ i ∈ range n, θ i)/n by
      linarith [div_nonneg a p.le,pi_pos])
    (min_le_left (π/2) (L/n))
    (le_min ((div_le_iff₀ p).mpr (by linarith)) (div_le_div_of_nonneg_right budget p.le))
  exact add_le_add le_rfl (((sum_le_sum each).trans (total n hn θ ang)).trans
    (mul_le_mul_of_nonneg_left c p.le))

/-- Mass at the left of any cut, prior to normalization. -/
theorem boundary (α : ℝ) (i : ℕ) :
    α^i + (∑ k ∈ range i, (1-α)*α^k) = 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ,pow_succ]
    linarith

theorem normalized (α x y : ℝ) (ha : 0 ≤ α)
    (hx : x = 1/(1+α)) (hy : y = α*x) :
    x+y=1 ∧ x-y=(1-α)/(1+α) := by
  rw [hy,hx]
  constructor <;> field_simp

/-- For adjacent states with root ratio t, the two sides
    contribute equally to the overlap. -/
theorem overlap (t : ℝ) :
    ((1-t^2)/(1+t^2))^2+(2*t/(1+t^2))^2 = 1 := by
  field_simp
  ring

theorem realize (s : ℝ) (hs : 0 ≤ s) :
    let α := (1-s)/(1+s)
    (1-α)/(1+α) = s := by
  dsimp
  have p : 0 < 1+(1-s)/(1+s) := by
    rw [add_comm,← neg_lt_iff_pos_add,lt_div_iff₀ (by positivity)]
    linarith
  rw [div_eq_iff p.ne']
  field_simp
  ring

theorem decision (n α : ℝ) (ha : 0 ≤ α) :
    2/(1+α)+(n-1)*((1-α)/(1+α)) = 1+n*((1-α)/(1+α)) := by
  field_simp
  ring

#print axioms chain
#print axioms twoBins
#print axioms cut
#print axioms total
#print axioms sharp
#print axioms boundary
#print axioms normalized
#print axioms overlap
#print axioms realize
#print axioms decision
end TickGuess
