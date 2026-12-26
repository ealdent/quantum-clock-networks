import Formal.ClockMeterForm

/-!
Equal coherent access to both windings. The reference mode and
the symmetric superposition are measured on one whole ring. Neither
orientation nor a hidden record is supplied to this readout.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open Readout
open scoped ComplexConjugate

def windings (e : (n:ZMod q) ≠ 0) : Modes (Basis n q) :=
  ⟨travel false n q,travel true n q,(traveling false e).2,(traveling true e).2,
    opposite false e⟩

theorem sides (e : (n:ZMod q) ≠ 0) :
    dot (rest n q) (bright (windings e)) = 0 := by
  unfold bright
  rw [linear_dot]
  dsimp only [windings]
  rw [orthogonal false e,orthogonal true e,mul_zero,add_zero]

def common (e : (n:ZMod q) ≠ 0) : Modes (Basis n q) :=
  ⟨rest n q,bright (windings e),(stationary e).2,bright_unit _,sides e⟩

def reader (e : (n:ZMod q) ≠ 0) := interferometer n (common e)

variable (b : Bool) (t : ZMod n) (e : (n:ZMod q) ≠ 0)

theorem in_phase : dot (common e).h (travel b n q) = half := by
  cases b
  · exact (bright_overlap (windings e)).1
  exact (bright_overlap (windings e)).2

theorem ground_read :
    (reader e).effect t (rest n q) (rest n q) = 1/(n:ℂ) := by
  change pairForm (common e) t (common e).g (common e).g = _
  rw [pairForm,dot_self,(common e).low,(common e).distinct,disjoint,Complex.ofReal_one]
  ring

theorem moving_read :
    (reader e).effect t (travel b n q) (travel b n q) = 1/(n:ℂ) := by
  change pairForm (common e) t _ _ = _
  rw [pairForm,dot_self,(traveling b e).2,Complex.ofReal_one]
  have k : dot (common e).g (travel b n q) = 0 := orthogonal b e
  rw [k,← dual (common e).g (travel b n q),k,map_zero]
  ring

theorem paired_read :
    (reader e).effect t (rest n q) (travel b n q) =
    half * phase false t / n := by
  change pairForm (common e) t (common e).g _ = _
  rw [pairForm,in_phase,dot_self,(common e).low,(common e).distinct,Complex.ofReal_one,
    show dot (common e).g (travel b n q) = 0 from orthogonal b e]
  ring

theorem reaches_half :
    (reader e).coefficient (rest n q) (travel b n q) = half := by
  have k (t : ZMod n) :
      conj (phase false t) * (reader e).effect t (rest n q) (travel b n q) = half/n := by
    rw [paired_read]
    linear_combination (half/(n:ℂ))*phase_norm false t
  rw [Meter.coefficient]
  simp only [k,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n : (n:ℂ) ≠ 0)]

theorem optimum (P : Meter n (Basis n q)) :
    min (Complex.normSq (P.coefficient (rest n q) (travel false n q)))
        (Complex.normSq (P.coefficient (rest n q) (travel true n q))) ≤
    Complex.normSq ((reader e).coefficient (rest n q) (travel b n q)) := by
  rw [reaches_half b e,half_sq]
  exact P.worst _ (windings e) (stationary e).2

end ClockNetwork.Resonance
