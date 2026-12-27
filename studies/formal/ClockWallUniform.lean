import Formal.ClockWallInvisible
import Formal.ClockThreshold

/-!
A spatial deformation that only depends on the position of the wall
has exactly the one-particle cost. The lifted event is scored on the
full product space without observing either the wall count or color.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable {B : Type} [Fintype B] (e : (n:ZMod q) ≠ 0)
variable (F : Board (graph n) B) (h : Program.Field (ZMod n))

def plain (n q : ℕ) : Index n q → ℂ := fun _ => base q
omit [NeZero n] [Fact (2 < n)] in
theorem plain_unit : Aligned (plain n q) := by
  intro t
  simp [weight,plain,ZMod.card,scale]

def uniformWave (F : Board (graph n) B) (h : Program.Field (ZMod n)) (q : ℕ) (w : ZMod n → ℂ) :=
  embed (plain n q) (profile F h w)

include e

theorem transfer (d : Index n q → ℂ) (a : Aligned d) (v : Program.Wave (graph n) B)
    (P : Input n → State (graph n) B → Prop) (Q : Input n → Space n q B → Prop)
    (same : ∀ p y (c : ZMod q), Q p (put c y) ↔ P p y) :
    report (embed d v) Q = ∑ p, ∑ x, if P p x then Complex.normSq (v p x) else 0 := by
  refine sum_congr rfl fun p _ => ?_
  rw [sum_fibers e]
  have g (z : Space n q B) : (if Single z.1 then 0 else
      if Q p z then Complex.normSq (embed d v p z) else 0) = 0 := by
    by_cases k : Single z.1 <;> simp [embed,assemble,k]
  simp only [g,sum_const_zero,add_zero]
  simp only [embed,assembled e,same,Complex.normSq_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases j : P p x
  · simp only [j,if_true,← sum_mul]
    rw [show (∑ c, Complex.normSq (d (x.1,c))) = 1 from a _,one_mul]
  simp [j]

theorem uniform_energy (w : ZMod n → ℂ) :
    joint F h (uniformWave F h q w) = weight (grad w) := by
  have k : uniformWave F h q w = history F h (fun r : Index n q => base q * w r.1) := by
    funext p z
    simp only [uniformWave,history,embed,assemble,plain,profile,lift]
    split_ifs <;> ring
  rw [k,history_energy F h e,kinetic,weight,Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  change (∑ _ : ZMod q, Complex.normSq (base q * w t - base q * w (t-1))) =
    Complex.normSq (w t - w (t-1))
  simp only [← mul_sub,Complex.normSq_mul,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    ← mul_assoc,scale,one_mul]

theorem uniform_mass (w : ZMod n → ℂ) :
    mass (uniformWave F h q w) = Circle.multiplicity n * weight w := by
  rw [uniformWave,embed_mass e _ _ plain_unit]
  apply profile_norm; intro p
  rw [lift_weight,sum_site_real _ (fun t => Complex.normSq (w t))]
  rfl

omit [Fintype B] in
theorem observe_relay (i j : ZMod n) (b : Bool) (w : ZMod n → ℂ) :
    report (uniformWave (Program.forward (graph n) i) h q w)
      (fun p z => p i = b ∧ sent z.2 j = some true) =
      Complex.normSq (h.amp i b) * massAt (outputs j) (lift (relay (graph n) i b) w) := by
  rw [uniformWave,transfer e _ plain_unit _ (fun p x => p i = b ∧ outputs j x) _
    (fun _ _ _ => Iff.rfl),← binary_prior,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  by_cases k : p i = b
  · simp only [k,true_and,if_true,profile_scale,run_forward,Complex.normSq_mul,massAt,
      Intervention.hit,mul_sum]
    exact sum_congr rfl fun _ _ => by split <;> simp
  simp [k]

end ClockNetwork.Wall
