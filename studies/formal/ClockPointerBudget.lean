import Formal.ClockPointerParity

/-!
Keep the Hamiltonian fixed. Lower bound the energy for the full
joint distribution of settings, even if it is correlated, the reports
are wrong, or the clocks are excited.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

variable {X : Type} [Fintype X]

open scoped Real
abbrev Table := Bool → Bool → ℝ
def transpose (P : Table) : Table := fun k l => P l k
def fee (P : Table) := (∑ k, ∑ l, (√(P k l) - √(P (!k) l))^2) / 4
def budget (P : Table) := fee P + fee (transpose P)

variable (w : Joint X)
def slice (k l : Bool) : Vector (Reply × Reply × X) :=
  fun b => w (k,b.1) (l,b.2.1) b.2.2

theorem slice_weight (k l) : weight (slice w k l) = settings w k l := by
  simp only [slice,weight,Fintype.sum_prod_type,settings]

theorem split_total : total w = ∑ k, ∑ l, settings w k l := by
  simp only [total,Fintype.sum_prod_type,settings]
  exact sum_congr rfl fun _ _ => sum_comm

theorem transposed : settings (reflect w) = transpose (settings w) := by
  funext k l
  exact sum_comm

theorem sum_rule (u v : Vector X) :
    (√(weight u) - √(weight v))^2 ≤ weight (u-v) := by
  have r := Readout.cauchy v u
  rw [Complex.normSq_apply] at r
  have g : (Readout.dot v u).re ≤ √(weight u)*√(weight v) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (nonnegative _),Real.sq_sqrt (nonnegative _)]
    nlinarith [sq_nonneg (Readout.dot v u).im]
  have h := Readout.difference u v 1
  simp only [map_one,one_mul,← Pi.sub_def] at h
  nlinarith [Real.sq_sqrt (nonnegative u),Real.sq_sqrt (nonnegative v)]

theorem local_fee (r : Ket Bool) : fee (settings w) ≤ field (initial fair r) w := by
  have d : ∑ k, ∑ l, (√(settings w k l)-√(settings w (!k) l))^2 ≤ total (w-mirror w) := by
    rw [split_total]
    refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
    rw [← slice_weight,← slice_weight,← slice_weight]
    exact sum_rule (slice w k l) (slice w (!k) l)
  unfold fee
  linarith [parity w r,field_nn (initial fair r) (w+mirror w)]

theorem choice_mass (F : Settings X) (z : Label → Vector X) (k : Bool) :
    ∑ a, weight (gate F z (k,a)) = ∑ a, weight (z (k,a)) := by
  let t := fun a : Reply => a.map Bool.not
  have p : Function.Involutive t := by
    rintro (_|i)
    · rfl
    simp [t]
  have a : (∑ b, weight (no (F k) (z (k,t b)))) =
      ∑ b, weight (no (F k) (z (k,b))) :=
    Equiv.sum_comp p.toPerm (fun b => weight (no (F k) (z (k,b))))
  simp only [gate,split,sum_add_distrib]
  unfold t at a
  simp only [flip,a]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (conserved _ _).1

theorem flank_settings (F : Settings X) : settings (flank F w) = settings w := by
  funext k l
  exact sum_congr rfl fun a _ => choice_mass F (w (k,a)) l

theorem unaltered (M : Experiment X) : settings (dress M w) = settings w := by
  rw [dress,left,transposed,flank_settings,transposed,flank_settings]
  rfl

def expense (M : Experiment X) (H : Law X) (r s : Ket Bool) :=
  energy M H (initial fair r) (initial fair s) w

theorem lower (M : Experiment X) (H : Law X) (r s : Ket Bool) :
    budget (settings w) ≤ expense w M H r s := by
  rw [expense,energy,bare,budget,← unaltered w M,← transposed]
  exact le_add_of_nonneg_of_le (core_nn ..) (add_le_add (local_fee ..) (local_fee ..))

end ClockNetwork.Notebook
