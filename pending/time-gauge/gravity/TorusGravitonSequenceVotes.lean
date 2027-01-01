import TorusGravitonSequenceReadout

/-! # Ideal repeated-bit law and finite sample costs -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Sequence
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick.Infinite (End)
open Sample (Hilbert signal)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {v w x y : Hilbert} {M : End}
  {a b d δ ε t s h T : ℝ} {n : ℕ}

open Finset

def draw (t : ℝ) (b : Word n) := ∏ i, coin t (b i)
def score (b : Word n) := ∑ i, bit (b i)
def fluct (t : ℝ) (b : Word n) := score b - n * mean t
def vote (T : ℝ) (b : Word n) := calibrate T (score b/n)

theorem draw_nonneg (t : ℝ) (b : Word n) : 0 ≤ draw t b :=
  prod_nonneg fun _ _ => coin_nonneg _ _

theorem words (f : Word (n+1) → ℝ) :
    ∑ b, f b = ∑ j, ∑ w : Word n, f (Fin.cons j w) :=
  ((Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f).symm.trans
    (Fintype.sum_prod_type _)

theorem draw_cons (t : ℝ) (j : Bool) (b : Word n) :
    draw t (Fin.cons j b) = coin t j * draw t b := by
  rw [draw,Fin.prod_univ_succ,Fin.cons_zero]
  simp only [Fin.cons_succ,draw]

theorem fluct_cons (t : ℝ) (j : Bool) (b : Word n) :
    fluct t (Fin.cons j b) = bit j - mean t + fluct t b := by
  rw [fluct,score,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,fluct,score,Nat.cast_add,Nat.cast_one]
  ring

theorem draw_sum (n : ℕ) (t : ℝ) : ∑ b : Word n, draw t b = 1 := by
  induction n with
  | zero => simp [draw]
  | succ n ih =>
    rw [words]
    simp only [draw_cons,← Finset.mul_sum,ih,mul_one,coin_sum]

theorem fluct_mean (n : ℕ) (t : ℝ) : ∑ b : Word n, draw t b * fluct t b = 0 := by
  induction n with
  | zero => simp [fluct,score]
  | succ n ih =>
    rw [words]
    have he (j : Bool) (b : Word n) :
        draw t (Fin.cons j b) * fluct t (Fin.cons j b) =
          coin t j * (bit j - mean t) * draw t b + coin t j * (draw t b * fluct t b) := by
      rw [draw_cons,fluct_cons]
      ring
    simp_rw [he]
    simp only [sum_add_distrib,← Finset.mul_sum,ih,mul_zero,add_zero,draw_sum,mul_one,centered]

theorem fluct_variance (n : ℕ) (t : ℝ) :
    ∑ b : Word n, draw t b * (fluct t b)^2 = n * (1 - mean t^2) := by
  induction n with
  | zero => simp [fluct,score]
  | succ n ih =>
    rw [words]
    have he (j : Bool) (b : Word n) :
        draw t (Fin.cons j b) * fluct t (Fin.cons j b)^2 =
          coin t j * (bit j - mean t)^2 * draw t b +
          (2 * coin t j * (bit j - mean t)) * (draw t b * fluct t b) +
          coin t j * (draw t b * fluct t b^2) := by
      rw [draw_cons,fluct_cons]
      ring
    simp_rw [he]
    simp only [sum_add_distrib,← Finset.mul_sum,fluct_mean,ih,mul_zero,add_zero,draw_sum,mul_one,
      variance,← Finset.sum_mul,coin_sum,Nat.cast_add,Nat.cast_one]
    ring

theorem vote_risk (hn : 0 < n) (ht : |t| ≤ T) :
    ∑ b : Word n, draw t b * (vote T b - t)^2 ≤ sensitivity T ^ 2 / n := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  have he (b : Word n) :
      draw t b * (vote T b - t)^2 ≤
        sensitivity T ^ 2 / (n:ℝ)^2 * (draw t b * fluct t b^2) := by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (calibrate_error (score b/n) ht) 2
    rw [sq_abs,mul_pow,sq_abs,div_sub' h.ne',div_pow] at h₁
    exact (mul_le_mul_of_nonneg_left h₁ (draw_nonneg t b)).trans_eq
      (by unfold fluct; ring)
  refine (sum_le_sum fun b _ => he b).trans ?_
  rw [← Finset.mul_sum,fluct_variance]
  have hsq : 1 - mean t^2 ≤ 1 := sub_le_self _ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq h.le)
    (by positivity : 0 ≤ sensitivity T ^ 2 / (n:ℝ)^2)).trans_eq ?_
  field_simp

#print axioms draw_sum
#print axioms fluct_variance
#print axioms vote_risk

end ADM.Quantum.Osgood.Pair.Sequence
