import Formal.ClockEventOptimal

/-!
The largest variance of a binary function on a uniform
dial uses as close to half of its labels as possible.
Keep the integer rounding for odd lengths.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {d : ℕ} [NeZero d]

def bit {K : Type} (f : K → ℝ) := ∀ i, f i = 0 ∨ f i = 1
def fraction (d k : ℕ) := (k:ℝ)/d
def spread (p : ℝ) := p * (1-p)
def peak (d : ℕ) := spread (fraction d (d/2))

theorem pos_d : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
theorem interval {k : ℕ} (g : k ≤ d) : fraction d k ∈ Set.Icc (0:ℝ) 1 := by
  rw [fraction]
  exact ⟨by positivity,(div_le_iff₀ pos_d).mpr (by rw [one_mul];exact_mod_cast g)⟩

theorem peak_nonneg : 0 ≤ peak d := by
  have p := interval (Nat.div_le_self d 2)
  exact mul_nonneg p.1 (sub_nonneg.mpr p.2)

theorem peak_pos (h : 2 ≤ d) : 0 < peak d := by
  have p : 0 < (↑(d/2:ℕ):ℝ) := by exact_mod_cast (show 0 < d/2 by omega)
  have q : (↑(d/2:ℕ):ℝ) < d := by exact_mod_cast (show d/2 < d by omega)
  have r := pos_d (d:=d)
  rw [peak,spread,fraction]
  exact mul_pos (div_pos p r) (sub_pos.mpr ((div_lt_one r).mpr q))

theorem highest (k : ℕ) : spread (fraction d k) ≤ peak d := by
  have v : ((k:ℝ)-(↑(d/2:ℕ):ℝ)) * ((k:ℝ)+↑(d/2:ℕ)-(d:ℝ)) ≥ 0 := by
    rcases le_or_gt k (d/2) with g|g
    · apply mul_nonneg_of_nonpos_of_nonpos
      · exact sub_nonpos.mpr (by exact_mod_cast g)
      exact sub_nonpos.mpr (by exact_mod_cast (show k+d/2 ≤ d by omega))
    apply mul_nonneg
    · exact sub_nonneg.mpr (by exact_mod_cast g.le)
    exact sub_nonneg.mpr (by exact_mod_cast (show d ≤ k+d/2 by omega))
  have p := pos_d (d:=d)
  unfold peak spread fraction
  field_simp
  nlinarith only [v]

variable (f : ZMod d → ℝ)
theorem at_fraction (g : bit f) (p : ℝ) (j : ∑ i, f i = (d:ℝ)*p) :
    square f p = spread p := by
  have z (i : ZMod d) : (f i-p)^2 = (1-2*p)*f i + p^2 := by
    rcases g i with w|w <;> rw [w] <;> ring
  rw [square,div_eq_iff pos_d.ne']
  simp only [z,sum_add_distrib,← mul_sum,j,sum_const,card_univ,ZMod.card,nsmul_eq_mul,spread]
  ring

theorem variance_bound (g : bit f) (u : Source d) :
    weight (line f u) ≤ peak d * weight u := by
  let S := univ.filter (fun i => f i = 1)
  have a : ∑ i, f i = (d:ℝ) * fraction d S.card := by
    rw [fraction,mul_div_cancel₀ _ pos_d.ne']
    unfold S
    rw [← sum_boole]
    refine sum_congr rfl fun i _ => ?_
    rcases g i with r|r <;> simp [r]
  exact (line_bound f _ u).trans (mul_le_mul_of_nonneg_right
    ((at_fraction f g _ a).le.trans (highest _)) (weight_nn _))

end ClockNetwork.Event
