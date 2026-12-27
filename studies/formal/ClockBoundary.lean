import Formal.ClockTrajectory

/-!
The undetermined spin input can optionally be selected by one local
term per site. Only a free particle carrying both hands there feels
the term. This does not refer to an all-blank test on the network.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

open Readout

variable {A D B : Type} [Fintype A] [Fintype D]
variable (l : Gate A) (r : Gate D) (f : Policy (graph n) B)

theorem evolve_scale (a b : ℕ) (w : Spin A D) (c : ℂ) :
    evolve l r a b (fun s => c * w s) = fun s => c * evolve l r a b w s := by
  induction a with
  | zero =>
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [next_second,next_second,ih]
      funext i
      simp only [second,Gate.apply,mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm ..
  | succ a ih =>
    rw [next_first,next_first,ih]
    funext i
    simp only [first,Gate.apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem trajectory_scale (w : Spin A D) (c : ℂ) (z : Base n B) (s : A × D) :
    trajectory l r f (fun x => c * w x) z s = c * trajectory l r f w z s := by
  by_cases e : ValidAt f z
  · rw [trajectory,trajectory,if_pos e,if_pos e,evolve_scale]
  rw [trajectory,trajectory,if_neg e,if_neg e,Pi.zero_apply,mul_zero]

def free (z : Base n B) : Prop := z.1.2 z.1.1 = none ∧ z.2 = rest z.1.1

def perpendicular (w u : Spin A D) := fun x => u x - dot w u * w x

variable [Fintype B]

def pin (w : Spin A D) (u : Base n B → Spin A D) :=
  ∑ z, if free z then weight (perpendicular w (u z)) else 0

theorem pin_nn (w : Spin A D) (u : Base n B → Spin A D) : 0 ≤ pin w u :=
  sum_nonneg fun _ _ => by split <;> [exact positive _; exact le_rfl]

omit [Fintype B] [NeZero n] [Fact (2 < n)] in
theorem pin_scale (w : Spin A D) (h : weight w = 1) (c : ℂ) :
    perpendicular w (fun x => c * w x) = 0 := by
  have e : dot w (fun x => c * w x) = c := by
    simp only [dot,mul_left_comm _ c,← mul_sum]
    change c * dot w w = _
    rw [dot_self,h,Complex.ofReal_one,mul_one]
  funext x; rw [perpendicular,e,sub_self]; rfl

theorem pinned (w : Spin A D) (h : weight w = 1) (u : Base n B → Spin A D) :
    energy l r f u + pin w u = 0 ↔
      ∃ c : ℂ, u = trajectory l r f (fun s => c * w s) := by
  rw [add_eq_zero_iff_of_nonneg (nonneg ..) (pin_nn ..)]
  constructor
  · rintro ⟨a,b⟩
    have k (z : Base n B) (_ : z ∈ univ) :
        0 ≤ if free z then weight (perpendicular w (u z)) else 0 := by
      split <;> [exact positive _; exact le_rfl]
    have d := (sum_eq_zero_iff_of_nonneg k).mp b (start B 0) (mem_univ _)
    rw [if_pos (show free (start B 0) from ⟨rfl,rfl⟩),trivial_iff] at d
    have p : u (start B 0) = fun s => dot w (u (start B 0)) * w s :=
      funext fun x => sub_eq_zero.mp (congrFun d x)
    exact ⟨dot w (u (start B 0)),(determined l r f u a).trans (congrArg (trajectory l r f) p)⟩
  rintro ⟨c,rfl⟩
  refine ⟨selected .., sum_eq_zero fun z _ => ?_⟩
  by_cases g : free z
  · rw [if_pos g,trivial_iff]
    by_cases a : ValidAt f z
    · have d : z = start B z.1.1 := Prod.ext
        (Prod.ext rfl (a.1.unbound (track n) g.1)) g.2
      rw [d,started,pin_scale _ h]
    rw [trajectory,if_neg a]
    funext s; simp [perpendicular,dot]
  exact if_neg g

end ClockNetwork.Hands
