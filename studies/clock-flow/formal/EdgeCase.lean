import ClockFlow.PulseEnergy
import ClockFlow.GoldBound

/-! A matching example at every reciprocal square-root scale.
It even obeys one exact spectator test and both translations at zero. -/
noncomputable section
namespace ClockFlow.Golden.Waves
open Finset
variable {a x y u v h k t : ℝ} {N : ℕ} {i j m n : ℤ}

variable (g : Ratio a) (s : Scale N t)
include g s

theorem peak : N*t/4 ≤ clock a N t (N*t/2)-N*t/2 := by
  have w : 0 ≤ N*t := mul_nonneg (Nat.cast_nonneg _) s.pos.le
  have d : Tile a N t (N*t/2) 0 0 := by
    refine ⟨by simp,?_⟩
    rw [site,Int.cast_zero,zero_mul,add_zero,sub_zero,abs_of_nonneg (by linarith)]
    linarith
  rw [clock,d.calc_pulse g s,s.center,site,Int.cast_zero,zero_mul,add_zero,sub_zero,
    pos (by linarith),tent,show (N:ℝ)*t-N*t/2 = N*t/2 by ring,min_self,
    max_eq_right (by linarith)]
  linarith [mul_le_mul_of_nonneg_right s.half w]

theorem clock_cap : clock a N t (a+1) ≤ 4 := by
  have h := (ordered g s).monotone (show a+1 ≤ 1+1+1 by linarith [g.upper])
  have k := clock_step g s 0
  rw [zero_add,clock_zero g s] at k
  rw [clock_step g s (1+1),clock_step g s 1,k] at h
  linarith

theorem at_shift : clock a N t a = a := by
  have d : Tile a N t a 1 0 := by
    have v : (2:ℤ) ≤ N := by exact_mod_cast s.large
    refine ⟨by norm_num; omega,?_⟩
    simpa [site] using (mul_nonneg (Nat.cast_nonneg (α := ℝ) N) s.pos.le)
  rw [clock,d.calc_pulse g s]
  simp [site,bump]

theorem fit {r : ℝ} (d : 0 ≤ r) (p : (N:ℝ)*r^2 = 1) :
    Nonempty (Lifts (clock a N t) a r) := by
  let f : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective _ (ordered g s) (clock_rate g s).onto
  have ev (x : ℝ) : f x = clock a N t x := rfl
  have h (x : ℝ) : shifted f a (f x) = f (x+a) := by rw [shifted,f.symm_apply_apply]
  have z : Drift r (fun _ => 0) :=
    ⟨fun _ => by rw [abs_zero]; positivity,fun _ _ => by rw [sub_zero,abs_zero]; positivity⟩
  refine ⟨{
    forward := shifted f a
    reverse := fun y => y-1
    p := fun _ => 0
    q := fun _ => 0
    slow_p := z
    slow_q := z
    continuous := (clock_rate g s).cont
    inc := (ordered g s).monotone
    zero := clock_zero g s
    unit := by simpa [clock_zero g s] using clock_step g s 0
    cap := clock_cap g s
    first := h
    second := fun x => by
      have u := clock_step g s (x-1)
      rw [sub_add_cancel] at u
      linarith
    mono_p := fun _ _ l => f.monotone (add_le_add (f.symm.monotone l) le_rfl)
    mono_q := fun _ _ l => sub_le_sub l le_rfl
    hp := f.continuous.comp (f.symm.continuous.add continuous_const)
    hq := continuous_id.sub continuous_const
    cp := continuous_const
    cq := continuous_const
    test := ?_ }⟩
  have u : 40*t = r^4 := by
    apply mul_left_cancel₀ (show (N:ℝ)^2 ≠ 0 from by nlinarith [s.large])
    calc
      (N:ℝ)^2*(40*t) = 1 := by linarith [s.exactSize]
      _ = (N:ℝ)^2*r^4 := by rw [show (N:ℝ)^2*r^4 = (N*r^2)^2 by ring,p,one_pow]
  simp only [residue,sub_zero,show ∀ y : ℝ, y-1-y- -1 = 0 from fun y => by ring,
    zero_pow (by decide : 2 ≠ 0),add_zero]
  apply (low_energy g s f ev).trans
  rw [show t = r^4/40 by linarith,show 240*(N:ℝ)*(r^4/40)^3 =
    3/800*(N*r^2)*r^10 by ring,p]
  linarith [show 0 ≤ r^10 by positivity]

end ClockFlow.Golden.Waves
