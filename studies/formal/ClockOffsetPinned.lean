import Formal.ClockOffsetWalk

/-!
Sum the edge estimate before inserting the root tests.
The initial projection has support across different
settings, so it enters only after summing the sectors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Selection
variable (A B : Family (ZMod d) X) (φ ψ : Source d) (u : Space d X → ℂ)
theorem mass_split : weight u = ∑ p, ∑ l, weight (row u p l) := by
  simp only [weight,Space,Fintype.sum_prod_type,row,Choice,Flags,Device]

theorem frame_split (l : Flags) : weight (frame u l) = ∑ p, weight (row u p l) := by
  rw [weight,Fintype.sum_prod_type]
  rfl

theorem pinned (q : Profile) :
    q.level * weight u ≤ weight (frame u start) + cost A B u - rootLoss A B u := by
  rw [mass_split,frame_split,cost,rootLoss,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_le_sum fun p _ => walk A B p (row u p) q

theorem stable_if (q : Profile) (h : weight φ = 1) (k : weight ψ = 1)
    (e : dot (anchor A B φ ψ) (frame u start) = 0) :
    q.level * weight u ≤ energy A B φ ψ u := by
  have b := root_bound A B φ ψ u h k
  rw [removed,e,zero_smul,sub_zero] at b
  rw [energy]
  linarith only [b,pinned A B u q]

theorem frame_ground :
    frame (prepare A B φ ψ) start = amp 5 • anchor A B φ ψ := by
  funext z
  simp [frame,prepare,encode,anchor,prod,initialState,answer,valid,start,lag,record,mul_assoc]

theorem shift_exists (h : weight φ = 1) (k : weight ψ = 1) :
    ∃ c : ℂ, dot (anchor A B φ ψ) (frame (u-c • prepare A B φ ψ) start) = 0 := by
  let c := dot (anchor A B φ ψ) (frame u start) / amp 5
  refine ⟨c, ?_⟩
  rw [show frame (u-c • prepare A B φ ψ) start =
    frame u start - c • frame (prepare A B φ ψ) start from rfl]
  unfold c
  rw [dot_sub_r,dot_scale_r,frame_ground,dot_scale_r,dot_self,anchor_unit A B φ ψ h k,
    Complex.ofReal_one,mul_one,div_mul_cancel₀ _ amp_ne,sub_self]

end ClockNetwork.Offset
