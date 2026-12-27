import Formal.ClockWallGap
import Formal.ClockWallLimit

/-!
An orthogonal normalized state that passes every visible measurement.
Its excess energy is the upper bound in the gap estimate. Consequently
good records alone cannot certify preparation in the ground subspace.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

def tint (n q : ℕ) [NeZero n] [NeZero q] (r : Index n q) := base q * harmonic n q r

omit [Fact (2 < n)] in
theorem tint_unit : Aligned (tint n q) := by
  intro t
  simp only [weight,tint,Complex.normSq_mul,amplitude,mul_one,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,scale]

variable {B : Type} [Fintype B] (F : Board (graph n) B) (h : Program.Field (ZMod n))
variable (e : (n:ZMod q) ≠ 0)

def invisible (F : Board (graph n) B) (h : Program.Field (ZMod n)) (q : ℕ) [NeZero q] :=
  embed (tint n q) (Program.ground F h)

omit [NeZero q] [Fintype B] in
theorem linear_history (w : Index n q → ℂ) (c : ℂ) :
    history F h (fun r => c * w r) = fun p a => c * history F h w p a := by
  funext p a
  simp only [history,assemble,profile,lift]
  split_ifs <;> ring

omit [Fintype B] in
theorem invisible_eq :
    invisible F h q = history F h (fun r => (level (fixed (graph n)) * base q) * harmonic n q r) := by
  have k : level (fixed (graph n)) ≠ 0 := by
    rw [Ne,← Complex.normSq_eq_zero,level_sq]
    exact one_div_ne_zero (by exact_mod_cast (count_pos _).ne')
  simp only [mul_assoc]
  have t := scaled F h (level (fixed (graph n))) (tint n q)
  rw [div_self k] at t
  simp only [one_mul] at t
  exact t.symm

include e

theorem invisible_unit : mass (invisible F h q) = 1 :=
  (embed_mass e _ _ tint_unit).trans (Program.normalized F h (track n)).1

omit [NeZero n] [NeZero q] [Fact (2 < n)] e in
theorem dot_scale {X : Type} [Fintype X] (g u : X → ℂ) (c : ℂ) :
    dot g (fun x => c * u x) = c * dot g u := by
  rw [dot,dot,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem invisible_normal : normal F h (invisible F h q) := by
  intro v z
  rw [invisible_eq,linear_history]
  let c := level (fixed (graph n)) * base q
  change dot (pack v) (fun x => c * pack (history F h (harmonic n q)) x) = 0
  rw [dot_scale,trial_normal F h e v z,mul_zero]

theorem invisible_cost : joint F h (invisible F h q) = high n q := by
  have z := invisible_unit F h e
  rw [invisible_eq,history_mass F h e,weight_scale] at z
  rw [invisible_eq,history_energy F h e]
  let c := level (fixed (graph n)) * base q
  have a : delta (fun r => c * harmonic n q r) = fun r => c * delta (harmonic n q) r :=
    funext fun _ => (mul_sub ..).symm
  change kinetic (fun r => c * harmonic n q r) = _
  rw [kinetic,a,weight_scale]
  change Complex.normSq c * kinetic (harmonic n q) = _
  rw [harmonic_energy,high,
    eq_div_iff (multiplicity_pos n).ne']
  unfold c; linear_combination baseRate (n.lcm q) * z

theorem invisible_readout {Y : Type} [Fintype Y] (M : ZMod n → Probe (Visible n B) Y)
    (K : Paint n q → Probe (Visible n B) Y) (same : ∀ t c, K (texture t c) = M t) :
    observedBy K (invisible F h q) = observe M (Program.ground F h) :=
  embed_observable e _ _ tint_unit M K same

end ClockNetwork.Wall
