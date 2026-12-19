import Formal.ClockMoments

/-!
Near-ground states with different remote statistics. The same
particle profile is used for the two inputs. The energy and probabilities
below are ratios for unnormalised vectors, so no trials are discarded.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Circle
open Token

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

open Intervention

def massAt {V B : Type} [DecidableEq V] [Fintype V] [Fintype B] {G : SimpleGraph V}
    (P : State G B → Prop) (u : State G B → ℂ) := hit P u

omit [NeZero n] [Fact (2 < n)] in
theorem lift_hit {V B : Type} [DecidableEq V] [Fintype V] [Fintype B] {G : SimpleGraph V}
    (q : Track G) (f : Policy G B) (P : State G B → Prop) (w : V → ℂ) :
    massAt P (lift f w) =
      ∑ z : Pattern G, if P (answer q f z).val then Complex.normSq (w z.val.1) else 0 := by
  have e (a : State G B) : (if P a then Complex.normSq (lift f w a) else 0) =
      if Valid f a.1 a.2 then (if P a then Complex.normSq (w a.1) else 0) else 0 := by
    by_cases x : Valid f a.1 a.2 <;> simp [lift,x]
  simp only [massAt,hit,e]
  rw [sum_good f (fun a => if P a then Complex.normSq (w a.1) else 0)]
  refine Fintype.sum_equiv (refit q f) _ _ fun a => ?_
  have k : answer q f (refit q f a) = a := (refit q f).symm_apply_apply a
  rw [k]; rfl

variable {i j : ZMod n} {m : ℕ}

def tilted (i : ZMod n) (b : Bool) :=
  lift (relay (graph n) i b) (ramp i)

theorem tilted_count (e : i ≠ j) (p : n = 2*m) (h : pos i j = m) (b : Bool) :
    massAt (outputs j) (tilted i b) = if b = true then (2*routeMoment m : ℝ) else 0 := by
  let f := relay (graph n) i b
  let event (z : Pattern (graph n)) :=
    if outputs j (answer (track n) f z).val then Complex.normSq (ramp i z.val.1) else 0
  have eval (t : ZMod n) (g : Gap n) :
      event (choose t (some g)) =
      if b = true then ((if direct t g i j ∨ reverse t g i j then (radius i t)^2 else 0:ℕ):ℝ)
      else 0 := by
    unfold event f
    rw [answered e,location]
    split_ifs <;> first | simp [ramp,Complex.normSq_natCast,sq] <;> tauto
  have miss (t : ZMod n) : event (choose t none) = 0 := if_neg (answered_blank t i j b)
  rw [tilted,lift_hit (track n)]
  change (∑ z, event z) = _
  rw [← Equiv.sum_comp (pictures n) event,Fintype.sum_prod_type]
  change (∑ t, ∑ g : Option (Gap n), event (choose t g)) = _
  simp only [Fintype.sum_option,miss,zero_add,eval]
  by_cases k : b = true
  · simp only [k,if_true,← Nat.cast_sum,tilted_arrivals e p h,Nat.cast_mul,Nat.cast_ofNat]
  simp [k]

def totalMass {V B : Type} [DecidableEq V] [Fintype V] [Fintype B] {G : SimpleGraph V}
    (u : State G B → ℂ) := weight u

theorem total_ramp {B : Type} [Fintype B] (f : Policy (graph n) B) (p : n = 2*m) :
    totalMass (lift f (ramp i)) = multiplicity n * ((m:ℝ)*(2*m^2+1)/3) :=
  ramp_weight f i p

def observed (i j : ZMod n) (b : Bool) :=
  massAt (outputs j) (tilted i b) / totalMass (tilted i b)

def factor (m : ℕ) : ℝ := 3*((m:ℝ)-2)*(2*m-1)/(10*(2*(m:ℝ)^2+1))

omit [NeZero n] [Fact (2 < n)] in
theorem compute_ratio (p : n = 2*m) (k : 2 < n) :
    2 * (routeMoment m:ℝ) / (multiplicity n * ((m:ℝ)*(2*m^2+1)/3)) =
    factor m * ((((m+1).choose 3:ℝ) + (m+1).choose 3) / casesCount n) := by
  have l : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have u := multiplicity_pos n
  have a : (casesCount n : ℝ) = 2 * m * multiplicity n := by
    rw [casesCount,Nat.cast_mul,Nat.cast_add,Nat.cast_one,multiplicity,p,Nat.cast_mul,Nat.cast_ofNat]
  have z := polynomial m
  have y := choose_three m
  rw [a,factor,show (routeMoment m:ℝ) = ((m:ℝ)^3-m)*(m-2:ℝ)*(2*m-1)/120 by linarith,
    show ((m+1).choose 3:ℝ) = ((m:ℝ)^3-m)/6 by linarith]
  field_simp
  ring

theorem distortion (e : i ≠ j) (p : n = 2*m) (h : pos i j = m) :
    observed i j true - observed i j false = factor m * (signal i j true - signal i j false) := by
  have q : pos j i = m := by have := pos_rev e; omega
  rw [observed,observed,tilted_count e p h,tilted_count e p h,if_pos rfl,if_neg (by decide),
    zero_div,sub_zero,dark_signal e,sub_zero,signal_count e,if_pos rfl,q,h,
    show n+1-m = m+1 by omega,Nat.cast_add,tilted,total_ramp _ p]
  exact compute_ratio p Fact.out

omit [NeZero n] [Fact (2 < n)] in
theorem at_most (m : ℕ) (h : 2 ≤ m) : factor m ≤ 3/10 := by
  have k : 2 ≤ (m:ℝ) := by exact_mod_cast h
  rw [factor,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem visible (e : i ≠ j) (p : n = 2*m) (h : pos i j = m) :
    1/20 ≤ (signal i j true - signal i j false) - (observed i j true - observed i j false) := by
  have k : 2 < n := Fact.out
  rw [distortion e p h,← one_sub_mul]
  have b : 7/10 ≤ 1 - factor m := by linarith [at_most m (by omega)]
  exact (show (1:ℝ)/20 = 7/10 * (1/14) by norm_num).trans_le
    (mul_le_mul b (persistent_signal e) (by norm_num) (by linarith))

end ClockNetwork.Circle
