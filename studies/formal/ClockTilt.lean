import Formal.ClockStability

/-!
A soft deformation which changes records. The particle amplitude
is its graph distance from the sender. On an even cycle this changes
by exactly one across every edge, including the two turning points.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Circle
open Token

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

def radius (i t : ZMod n) := min (pos i t) (pos t i)

def ramp (i t : ZMod n) : ℂ := radius i t

variable {m : ℕ}

omit [Fact (2 < n)] in
section

omit [NeZero n] in
theorem symmetric (i t : ZMod n) : radius i t = radius t i := min_comm ..

theorem radius_pos (i t : ZMod n) :
    radius i t = min (pos i t) (n-pos i t) := by
  by_cases e : i = t
  · subst t; simp [radius,here]
  rw [radius,show n-pos i t = pos t i from by have := pos_rev e; omega]

theorem radius_small (i t : ZMod n) (h : pos i t + pos i t ≤ n) :
    radius i t = pos i t := by
  rw [radius_pos]; omega

omit [NeZero n] in
theorem square_half (m : ℕ) :
    6 * (∑ a ∈ range m, a^2 : ℕ) + 3*m^2 = m*(2*m^2+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]; nlinarith

omit [NeZero n] in
theorem square_ring (p : n = 2*m) :
    3 * ∑ a ∈ range n, (min a (n-a))^2 = m * (2*m^2+1) := by
  have e : (∑ a ∈ range n, (min a (n-a))^2) =
      ∑ a ∈ range m, a^2 + ∑ a ∈ range m, (a+1)^2 := by
    rw [show n = m+m by omega,sum_range_add,
      ← sum_range_reflect (fun a => (a+1)^2)]
    congr 1
    · exact sum_congr rfl fun a ha => by
        have := mem_range.mp ha
        rw [show min a (m+m-a) = a by omega]
    exact sum_congr rfl fun a ha => by
      have := mem_range.mp ha
      rw [show min (m+a) (m+m-(m+a)) = m-1-a+1 by omega]
  rw [e]
  have z := sum_range_succ' (fun a => a^2) m
  rw [sum_range_succ,zero_pow (by decide : 2 ≠ 0),add_zero] at z
  rw [← z]
  linarith [square_half m]

theorem ring_norm (i : ZMod n) (p : n = 2*m) :
    weight (ramp i) = (m:ℝ) * (2*m^2+1) / 3 := by
  have h : 3 * (∑ t, radius i t ^ 2) = m * (2*m^2+1) := by
    rw [← square_ring p,← Fin.sum_univ_eq_sum_range (fun a => (min a (n-a))^2)]
    congr 1
    refine Fintype.sum_equiv (outCoord i) _ _ fun t => ?_
    rw [radius_pos]; rfl
  rw [eq_div_iff (by norm_num : (3:ℝ) ≠ 0),mul_comm]
  have c (t) : Complex.normSq (ramp i t) = (↑(radius i t ^ 2):ℝ) := by
    simp [ramp,Complex.normSq_natCast,sq]
  simp only [weight,c,← Nat.cast_sum]
  exact_mod_cast h

end

theorem slope (i t : ZMod n) (p : n = 2*m) :
    radius i (t+1) = radius i t + 1 ∨ radius i t = radius i (t+1) + 1 := by
  rw [radius_pos,radius_pos]
  have l := forward i t
  have d := pos_lt i t
  have two : 2 < n := Fact.out
  omega

theorem ramp_grad (i t : ZMod n) (p : n = 2*m) : Complex.normSq (grad (ramp i) t) = 1 := by
  have h := slope i (t-1) p
  rw [sub_add_cancel] at h
  unfold grad ramp
  rcases h with c|c <;> rw [c] <;> push_cast <;>
    first | rw [show (radius i (t-1) : ℂ) + 1 - radius i (t-1) = 1 by ring,map_one]
          | rw [show (radius i t : ℂ) - (radius i t + 1) = -1 by ring,Complex.normSq_neg,map_one]

variable {B : Type} [Fintype B] (f : Policy (graph n) B)

theorem ramp_energy (i : ZMod n) (p : n = 2*m) :
    Token.energy f (lift f (ramp i)) = n := by
  rw [lift_energy f (track n),cycle_energy,weight]
  simp [fun t => ramp_grad i t p,ZMod.card]

theorem ramp_weight (i : ZMod n) (p : n = 2*m) :
    weight (lift f (ramp i)) = multiplicity n * ((m:ℝ)*(2*m^2+1)/3) := by
  rw [lift_weight,sum_site_real f (fun t => Complex.normSq (ramp i t)),
    ← ring_norm i p]; rfl

def cost (m : ℕ) : ℝ := 6 / (multiplicity (2*m) * (2*(m:ℝ)^2+1))

theorem ramp_cost (i : ZMod n) (p : n = 2*m) :
    Token.energy f (lift f (ramp i)) / weight (lift f (ramp i)) = cost m := by
  have k : 2 < n := Fact.out
  have l : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have u := multiplicity_pos (2*m)
  rw [ramp_energy f i p,ramp_weight f i p,p,cost]
  push_cast; field_simp; norm_num

end ClockNetwork.Circle
