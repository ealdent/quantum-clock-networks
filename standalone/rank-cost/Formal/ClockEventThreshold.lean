import Formal.ClockEventAccuracy

/-!
Exact threshold for reporting both dials perfectly
under the bound on every union of reported answers.
The price is independent of the reference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (L : Model d X Y) (r : Y → ℂ) (h : weight r = 1)
variable (M : Choice d → Operator (Space d X × Y)) (ε : ℝ) (b : 0 ≤ ε)
local notation "β" => fraction d (d/2)
include b d2 h
theorem robust (m : grouped L M ε) :
    success L r M ≤ 1-β*(1-ε/charge L) := by
  obtain ⟨S,k⟩ := half_set (d:=d)
  have z := signal d2 L _ r h ε b (m.2 S) _ (flag_bit S) k
  have a : separation (flag S) (answer L r M S) ≤ ε/charge L :=
    (le_abs_self _).trans ((le_div_iff₀ (charge_pos d2 L)).mpr ((mul_comm ..).le.trans z))
  exact (accuracy d2 L r h M ε m S k).trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_left a _) (interval (Nat.div_le_self _ _)).1) _)

theorem perfect :
    (∃ N, grouped L N ε ∧ success L r N = 1) ↔ charge L ≤ ε := by
  refine ⟨?_,fun u => ⟨_,direct L ε u,direct_success L r h⟩⟩
  rintro ⟨N,k,w⟩
  have v := robust d2 L r h N ε b k
  rw [w] at v
  have p : 0 < β := pos_of_mul_pos_left (peak_pos d2)
    (sub_nonneg.mpr (interval (Nat.div_le_self _ _)).2)
  by_contra! z
  have u := mul_pos p (sub_pos.mpr ((div_lt_one (charge_pos d2 L)).mpr z))
  linarith only [u,v]

omit h d2 b in
theorem even (e : Even d) : charge L = |L.a| := by
  have j : (↑(d/2:ℕ):ℝ)*2=d := by
    exact_mod_cast (show d/2*2=d by obtain ⟨k,hk⟩ := e;omega)
  have t : fraction d (d/2) = 1/2 := (div_eq_div_iff pos_d.ne' (by norm_num)).mpr
    (by rw [one_mul];exact j)
  rw [charge,peak,t,spread,show (1:ℝ)/2*(1-1/2)=(1/2:ℝ)^2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  ring

end ClockNetwork.Event
