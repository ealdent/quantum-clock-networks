import Formal.ClockWitnessVariance

/-!
Zero cost leaves only the zero Fourier component. In the time
basis the entire memory vector is independent of the reading,
including its phase and all degrees of freedom inaccessible to a meter.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {d : ℕ} [NeZero d]

variable (w : Tags d Y)
theorem absent (h : penalty w = 0) {q : ZMod d} (e : q ≠ 0) : change w q = 0 := by
  have k := (sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (cost_nn i) (weight_nn (change w i)))).mp h q (mem_univ q)
  exact (Selection.weight_zero _).mp ((mul_eq_zero.mp k).resolve_left (cost_pos e).ne')

theorem constant_tag (h : penalty w = 0) (t : ZMod d) :
    w t = amp d • change w 0 := by
  calc
    _ = recover (change w) t := congrFun (rewind w).symm t
    _ = _ := by
      rw [recover,expand_eq,sum_eq_single (0:ZMod d)]
      · rw [four,mul_zero,phase_zero,mul_one]
      · exact fun q _ n => by rw [absent w h n,smul_zero]
      simp

omit [Fintype Y] in
theorem dc (v : Y → ℂ) :
    change (fun _ : ZMod d => amp d • v) = fun q => if q = 0 then v else 0 := by
  have e : recover (fun q : ZMod d => if q = 0 then v else 0) =
      fun _ : ZMod d => amp d • v := by
    funext t
    rw [recover,expand_eq,sum_eq_single (0:ZMod d)]
    · rw [if_pos rfl,four,mul_zero,phase_zero,mul_one]
    · exact fun q _ n => by rw [if_neg n,smul_zero]
    simp
  rw [← e,forward]

theorem zero_iff : penalty w = 0 ↔ ∃ v, ∀ t, w t = amp d • v := by
  refine ⟨fun h => ⟨change w 0,constant_tag w h⟩,?_⟩
  rintro ⟨v,h⟩
  rw [funext h,penalty,dc]
  refine sum_eq_zero fun q _ => ?_
  by_cases n : q = 0
  · simp [n,cost]
  simp [n,weight]

end ClockNetwork.Witness
