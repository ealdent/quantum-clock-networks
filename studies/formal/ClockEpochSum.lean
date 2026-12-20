import Formal.ClockEpochToggle

/-!
Specialize the coins to differences of eigenvalues.
The generator on two copies has eigenvalues given by
pair sums. No rationality or long-time limit is needed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Epoch
open Readout Resonance Register Offset Apparatus Grouped

open ExchangeRead EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

def gaps (F : Z → ℝ) (x : Z × Z) := F x.1 - F x.2
def gather (F : Z → ℝ) (x : Z × Z) := F x.1 + F x.2
def dates (F : Z → ℝ) := time (gaps F)
def menu (F : Z → ℝ) (k : Coins (Z × Z)) := phase F (dates F k)

omit [Fintype Z] in
theorem unit (F : Z → ℝ) (t : ℝ) : UnitPhases (phase F t) := fun _ => ToneRead.unit _

omit [Fintype Z] in
theorem compose (F : Z → ℝ) (ρ : Mat Z) (t s : ℝ) :
    shifted F (shifted F ρ t) s = shifted F ρ (t+s) := by
  ext i j
  rw [entry,entry,entry,← mul_assoc,← ToneRead.add,angle,angle,angle,add_comm t,mul_add]

omit [Fintype Z] in
theorem origin (F : Z → ℝ) (ρ : Mat Z) (t u s : ℝ) (f : Bool) :
    twins F (rotate (phase F u) ρ) t s f = twins F ρ (u+t) s f := by
  change twins F (shifted F ρ u) _ _ _ = _
  rw [twins,compose,compose,twins,add_assoc]

omit [Fintype Z] in
theorem collective (F : Z → ℝ) (t : ℝ) : tag (phase F t) = phase (gather F) t := by
  funext x;rw [tag,ExchangeRead.phase,ExchangeRead.phase,ExchangeRead.phase,gather,add_mul,ToneRead.add]

theorem vanish (g : F i ≠ F j) : multiplier (menu F) i j = 0 := by
  have h : gaps F (i,j) ≠ 0 := sub_ne_zero.mpr g
  simp only [multiplier,menu,ExchangeRead.phase,ToneRead.conj_spin,← ToneRead.add,← sub_eq_add_neg,
    ← sub_mul]
  have v := cancel_time h
  rw [Subsingleton.elim (fun a b : Z × Z => Classical.propDecidable (a=b))
    (inferInstance : DecidableEq (Z × Z))] at v
  exact v

theorem survives (g : F i = F j) :
    multiplier (menu F) i j = (Fintype.card (Coins (Z × Z)):ℂ) :=
  same (g:=menu F) (fun _ => unit _ _) i j (fun _ => by rw [menu,ExchangeRead.phase,ExchangeRead.phase,g])

theorem dephase (F : Z → ℝ) (ρ : Mat Z) (T : Operator Z) :
    ∑ k, BinaryStates.probability T (shifted F ρ (dates F k)) =
      (Fintype.card (Coins (Z × Z)):ℝ) *
        ∑ x, ∑ y, if F y = F x then (component T x y * ρ y x).re else 0 := by
  change ∑ k, BinaryStates.probability T (rotate (menu F k) ρ) = _
  rw [ExchangeRead.average,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases g : F y = F x
  · rw [if_pos g,survives g,mul_left_comm,← Complex.ofReal_natCast,Complex.re_ofReal_mul]
  rw [if_neg g,vanish g,zero_mul,mul_zero,Complex.zero_re,mul_zero]

end ClockNetwork.Epoch
