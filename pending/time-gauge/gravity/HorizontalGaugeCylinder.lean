import HorizontalGaugeInvariants

/-! # Finite smooth witnesses with an exact DeWitt response -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic

theorem tape_const (r n : ℕ) (x v : V) (c : ℝ) :
    tape r (fun _ => c) n x v = 0 := by
  have he := add_pow (1:ℝ) (-1) (r+1)
  simp only [add_neg_cancel,zero_pow (Nat.succ_ne_zero r),one_pow,one_mul] at he
  rw [tape,← Finset.sum_mul,← he,zero_mul,mul_zero]

theorem tape_deriv {F : ℝ → V → ℝ} {k : ℝ}
    (hf : ∀ y, HasDerivAt (fun t => F t y) k 0) (r n : ℕ) (x v : V) :
    HasDerivAt (fun t => tape r (F t) n x v) 0 0 := by
  have ht := (HasDerivAt.fun_sum (u:=Finset.range (r+2)) fun i _ =>
      (hf (x+((i:ℝ)/(2:ℝ)^n) • v)).const_mul
        ((-1:ℝ)^(r+1-i)*((r+1).choose i:ℝ))).const_mul (Real.sqrt ((2:ℝ)^n)^(2*r+1))
  convert ht using 1
  exact (tape_const r n x v k).symm

def output (r : ℕ) (x v : V) (j : ℕ) (U B : V → ℝ) : ℝ :=
  prediction (B x) (fun n => tape r U n x v) (fun n => tape r B n x v) j

def witness (r : ℕ) (x v : V) (j : ℕ) (U B : V → ℝ) : ℝ :=
  clip (U x) - output r x v j U B

theorem witness_bound (r : ℕ) (x v : V) (j : ℕ) (U B : V → ℝ) :
    |witness r x v j U B| ≤ 1 := by
  have h := clip_bound (U x)
  have h' := prediction_bound (B x) (fun n => tape r U n x v) (fun n => tape r B n x v) j
  unfold witness output
  rw [abs_le]
  constructor <;> linarith

theorem gain_abs (x : ℝ) : |gain x| ≤ 1 := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [show gain x = -gain (-x) by unfold gain; ring,abs_neg,
      abs_of_pos (gain_bound (neg_pos.mpr h)).1]
    exact (gain_bound (neg_pos.mpr h)).2
  · norm_num [gain]
  rw [abs_of_pos (gain_bound h).1]
  exact (gain_bound h).2

private theorem stat_deriv {a : ℝ → ℕ → ℝ}
    (h : ∀ i, HasDerivAt (fun t => a t i) 0 0) (j : ℕ) :
    HasDerivAt (fun t => stat (a t) j) 0 0 := by
  have ht := (HasDerivAt.fun_sum (u:=Finset.range (2^j)) fun i _ =>
    (h i).pow 2).const_mul ((↑(2^j:ℕ) : ℝ)⁻¹)
  simp only [mul_zero,Finset.sum_const_zero] at ht
  exact ht

private theorem denominator (a b : ℕ → ℝ) (B : ℝ) (j : ℕ) :
    0 < ((1:ℝ)/2)^j + stat b j + 8*B^2 * stat a j := by
  have h1 := stat_nonneg a j
  have h2 := stat_nonneg b j
  positivity

theorem output_deriv {U B : ℝ → V → ℝ} {k : ℝ}
    (hu : ∀ y, HasDerivAt (fun t => U t y) k 0)
    (hb : ∀ y, HasDerivAt (fun t => B t y) 0 0)
    (r : ℕ) (x v : V) (j : ℕ) :
    HasDerivAt (fun t => output r x v j (U t) (B t)) 0 0 := by
  have h₁ := stat_deriv (a:=fun t n => tape r (U t) n x v)
    (fun n => tape_deriv hu _ _ _ _) j
  have h₂ := stat_deriv (a:=fun t n => tape r (B t) n x v)
    (fun n => tape_deriv hb _ _ _ _) j
  have ht := h₂.div ((h₂.const_add (((1:ℝ)/2)^j)).add
    ((((hb x).pow 2).const_mul 8).mul h₁)) (denominator _ _ _ _).ne'
  simp only [mul_zero,zero_mul,add_zero,sub_zero,zero_div] at ht
  exact ht

theorem witness_deriv {U B : ℝ → V → ℝ} {N : ℝ}
    (hu : ∀ y, HasDerivAt (fun t => U t y) (-3*N/4) 0)
    (hb : ∀ y, HasDerivAt (fun t => B t y) 0 0)
    (r : ℕ) (x v : V) (j : ℕ) :
    HasDerivAt (fun t => witness r x v j (U t) (B t)) (N * gain (U 0 x)) 0 := by
  have ht := (clip_deriv (hu x)).sub (output_deriv hu hb r x v j)
  rw [sub_zero] at ht
  exact ht

variable {U B : V → ℝ} {r : ℕ} {x v : V}

def Sound (r : ℕ) (x v : V) (U B : V → ℝ) : Prop :=
  Signal (U x) (B x) (fun n => tape r U n x v) (fun n => tape r B n x v)

theorem Sound.limit (h : Sound r x v U B) :
    Tendsto (fun j => witness r x v j U B) atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x:=clip (U x))).sub (Signal.converges h)
  rw [sub_self] at ht
  exact ht

#print axioms tape_deriv
#print axioms witness_bound
#print axioms witness_deriv
#print axioms Sound.limit
end Kinetic
end ADM.MovingGauge.Horizontal
