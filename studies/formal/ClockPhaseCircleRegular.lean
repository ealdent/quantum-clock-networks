import Formal.ClockPhaseCircleMaximum

/-!
The comparison rule is a regular polygon at doubled angles. Its first m−1 moments vanish by finite Fourier orthogonality.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCircle
open Readout Resonance Register Offset Apparatus Grouped

open Real
open BandClock (node tick)
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {z : ℝ} {m n k : ℕ} {x u t : ℝ}
variable {v b : J → ℝ}
open Filter Topology


def phase (i : Fin m) := (i.val:ℝ)*π/m
def flat (m : ℕ) (z : ℝ) (_ : Fin m) := z/m

theorem total (p : 0 < m) (z : ℝ) : ∑ i, flat m z i = z := by
  simp only [flat,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem short (i : Fin m) : phase i ∈ Set.Ico (0:ℝ) π := by
  have h : (i.val:ℝ) < m := by exact_mod_cast i.isLt
  have p : 0 < (m:ℝ) := by exact_mod_cast i.pos
  refine ⟨by unfold phase;positivity,(div_lt_iff₀ p).mpr ?_⟩
  rw [mul_comm π]
  exact mul_lt_mul_of_pos_right h pi_pos

theorem vanished (q : 0 < k) (h : k < m) :
    ∑ i : Fin m, cos ((k:ℝ)*(2*phase i)) = 0 := by
  have c := BandClock.characters (q.trans h) h
  rw [if_neg q.ne] at c
  have r := congrArg Complex.re c
  simp only [pow_zero,map_one,one_mul,Complex.re_sum,BandClock.character,
    (ToneRead.components _).1,Complex.zero_re] at r
  refine Eq.trans (sum_congr rfl fun i _ => ?_) r
  unfold phase BandClock.tick
  congr 1
  ring

theorem regular (m : ℕ) (h : 0 ≤ z) : Rule m (flat m z) phase := by
  refine ⟨fun _ => div_nonneg h (Nat.cast_nonneg _),fun k p g => ?_⟩
  rw [moment]
  simp only [flat,← mul_sum,vanished p g,mul_zero]

theorem admissible (p : 0 < m) (h : 0 ≤ z) : Admissible m (flat m z) phase := by
  have e := regular m h
  refine ⟨e.weights,fun k q t => (e.cancels k q t).ge,?_⟩
  rw [total p]
  have b : z/m ≤ atom (flat m z) phase := by
    let i : Fin m := ⟨0,p⟩
    have q : phase i = 0 := by simp [phase,i]
    apply le_trans _ (single_le_sum (s:=univ)
      (f:=fun j : Fin m => if sin (phase j) = 0 then flat m z j else 0)
      (fun j _ => ite_nonneg (e.weights j) le_rfl) (mem_univ i))
    simp [q,flat]
  exact le_trans (by field_simp;exact le_rfl) (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg m))

end ClockNetwork.PhaseCircle
