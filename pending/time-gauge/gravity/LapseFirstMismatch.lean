import LapseFirstFamily
import LapseMatchNextTail

/-! # A necessary cost of evading locality on every large dyadic band -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

open Dual.Split Band

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {s : Array 1 E} {J : Cut E}

theorem split_pairing (J : Cut E) (s : Array 1 E) (N : ℕ) :
    paired (view J.keep s) N + paired (view J.drop s) N = paired s N := by
  induction N with
  | zero => simp only [paired,pairSum,range_zero,sum_empty,add_zero]
  | succ n ih =>
    rw [paired_increment,paired_increment,paired_increment]
    linarith only [ih,split_flux J s n,split_flux J s (n+1)]

def shell (s : Array 1 E) (n : ℕ) := paired s (n+n) - paired s n

theorem rise_shell (hr : Superquadratic s) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) * (C * (1 + Band.harmonic n)^2) < shell s n := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hr (|C|+1))
  have hmono : Monotone Band.harmonic :=
    fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h)
      (fun i _ _ => one_div_nonneg.mpr (r_pos i).le)
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 1] with n hn h₁
  let a := (|C|+1) * (1+Band.harmonic n)^2
  have h0 : 0 ≤ Band.harmonic n := sum_nonneg fun i _ => one_div_nonneg.mpr (r_pos i).le
  have hk (k : ℕ) (hk : n ≤ k) : a ≤ fluxSum s k :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add_left (hmono hk) 1) 2) (by positivity : 0 ≤ |C|+1)).trans (hm _ (hn.trans hk)).le
  have hsum (k : ℕ) : (k:ℝ) * a ≤ paired s (n+k) - paired s n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc,paired_increment,Nat.cast_succ]
      have ha : 0 ≤ a := by unfold a; positivity
      linarith only [ih,hk (n+k) (by omega),hk (n+k+1) (by omega),ha]
  apply lt_of_lt_of_le _ (hsum n)
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
    (lt_add_of_le_of_pos (le_abs_self _) zero_lt_one) (by positivity))
    (by exact_mod_cast (Nat.succ_le_iff.mp h₁))

theorem negative_shell (hr : Superquadratic (view J.keep s))
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ n, |paired s n| ≤ n*B) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, shell (view J.drop s) n < -((n:ℝ) * (C * (1+Band.harmonic n)^2)) := by
  filter_upwards [rise_shell hr (C+3*B)] with n hn
  have h0 : 0 ≤ Band.harmonic n := sum_nonneg fun i _ => one_div_nonneg.mpr (r_pos i).le
  have hn' := mul_le_mul_of_nonneg_left
    (one_le_pow₀ (le_add_of_nonneg_right h0 : 1 ≤ 1+Band.harmonic n) (n:=2))
    (by positivity : 0 ≤ (n:ℝ) * B)
  have hu := (abs_le.mp (h (n+n))).2
  rw [Nat.cast_add] at hu
  unfold shell at hn ⊢
  linarith only [split_pairing J s n,split_pairing J s (n+n),hn,hn',hu,(abs_le.mp (h n)).1]

#print axioms split_pairing
#print axioms rise_shell
#print axioms negative_shell

end ADM.LapseShell.First
