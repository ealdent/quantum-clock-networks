import Formal.ClockWallModes

/-!
The same trial works in the programmed Hamiltonian. Its norm counts
the legal words once per position and color. The field and all writes
have zero energy for any spatial amplitude.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

variable {B : Type} [Fintype B] (F : Board (graph n) B) (h : Program.Field (ZMod n))
variable (e : (n:ZMod q) ≠ 0) (w : Index n q → ℂ)
include e

omit [Fintype B] [NeZero q] in
theorem branch_mode (p : Input n) :
    history F h w p = mode (run F p) (fun r => init h p * w r) := by
  funext z
  by_cases k : Single z.1
  · obtain ⟨⟨⟨t,x⟩,c⟩,rfl⟩ := (image e z).mpr k
    change assemble _ p (put c (t,x)) = mode _ _ (atIndex (t,c) x)
    rw [assembled e,placed_mode _ e]; rfl
  have d : ¬ Legal (run F p) z := fun ⟨t,r,_⟩ => k ⟨t,r⟩
  simp [mode,d,history,assemble,k]

theorem history_cost : field h (history F h w) = 0 := by
  refine (all_inputs ..).mpr fun p i b z => ?_
  by_cases k : Single z.1
  · obtain ⟨⟨a,c⟩,rfl⟩ := (image e z).mpr k
    let v (c : ZMod q) := profile F h (fun t => w (t,c))
    change checkInput h (assemble v) p i b (put c a) = _
    rw [checkInput,assembled e,assembled e]
    exact (field_zero _ _).mp (profile_cost F h _) p i b a
  simp [checkInput,history,assemble,k]

theorem history_energy : joint F h (history F h w) = kinetic w := by
  rw [joint,history_cost F h e w,add_zero]
  have k (c : ℂ) : kinetic (fun r => c * w r) = Complex.normSq c * kinetic w := by
    rw [kinetic,show delta (fun r => c * w r) = fun r => c * delta w r from
      funext (fun _ => (mul_sub ..).symm), weight_scale]; rfl
  simp only [branch_mode F h e,mode_energy _ e,k,← sum_mul]
  change weight (init h) * _ = _
  rw [init_unit,one_mul]

theorem history_mass : mass (history F h w) = Circle.multiplicity n * weight w := by
  have b (c : ZMod q) : Program.norm (profile F h (fun t => w (t,c))) =
      Circle.multiplicity n * weight (fun t => w (t,c)) := by
    apply profile_norm; intro p
    rw [lift_weight,sum_site_real _ (fun t => Complex.normSq (w (t,c)))]
    rfl
  rw [history,assemble_mass e]
  simp only [b,← mul_sum,weight,Fintype.sum_prod_type]
  rw [sum_comm]

omit [Fintype B] [NeZero q] in
theorem recover_beta : beta h (history F h w) = w := by
  funext r
  rw [beta,history,sheets e,component]
  have a : column (profile F h (fun t => w (t,r.2))) r.1 =
      fun p => init h p * w r := by
    funext p; simp [column,top,profile,lift,valid_blank]
  rw [a,dot]
  simp only [← mul_assoc,← sum_mul]
  change dot (init h) (init h) * w r = _
  rw [dot_self,init_unit,Complex.ofReal_one,one_mul]

end ClockNetwork.Wall
