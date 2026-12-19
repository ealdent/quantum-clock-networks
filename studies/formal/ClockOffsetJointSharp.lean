import Formal.ClockOffsetJointBound

/-!
Exact energy minima with and without excluding the
target ray. It suffices that the free device has a unit
floor vector orthogonal to the required initialization.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (φ ψ : Source d) (F : Operator (Device d X)) (a : ℝ)
def spectrumTest (exclude : Bool) : Set ℝ := {r | ∃ u, 0 < weight u ∧
  (exclude = true → dot (prepare A B φ ψ) u = 0) ∧ value A B φ ψ F a u = r * weight u}

variable {E b : ℝ} (s : Conserving A B F E) (f : Selection.Lower F b) (ha : 0 ≤ a)
variable (h : weight φ = 1) (k : weight ψ = 1) (q : Profile)
variable (v : Device d X → ℂ) (hv : weight v = 1) (e : Eigen F b v)
variable (o : dot (initialState A B) v = 0)
include s h k hv e o

theorem competitor (exclude : Bool) : b+a*q.level ∈ spectrumTest A B φ ψ F a exclude := by
  refine ⟨trial A B q v (inputs φ ψ),?_,fun _ => orth_trial A B q v _ _ o,?_⟩
  · rw [trial_mass A B q v _ hv,inputs_weight,h,k,mul_one,one_mul]
    exact q.size_pos
  rw [components,Selection.eigen_energy _ _ _ (trial_sector A B F s v e q _),
    trial_sources A B q v φ ψ h k,trial_cost A B q v _ hv o,add_mul,mul_assoc a]

include f ha

theorem orth_minimum :
    IsLeast (spectrumTest A B φ ψ F a true) (b+a*q.level) := by
  refine ⟨competitor A B φ ψ F a s h k q v hv e o true,?_⟩
  rintro r ⟨u,l,w,g⟩
  exact le_of_mul_le_mul_right ((joint_orthogonal A B φ ψ F a f ha h k q u (w rfl)).trans_eq g) l

theorem ground_minimum :
    IsLeast (spectrumTest A B φ ψ F a false) (min E (b+a*q.level)) := by
  constructor
  · rcases le_total E (b+a*q.level) with p|p
    · rw [min_eq_left p]
      exact ⟨prepare A B φ ψ,by rw [(ground A B φ ψ h k).1];norm_num,
        by simp,Selection.eigen_energy _ _ _ (target_sector A B φ ψ F a s h k)⟩
    rw [min_eq_right p]
    exact competitor A B φ ψ F a s h k q v hv e o false
  rintro r ⟨u,l,_,g⟩
  exact le_of_mul_le_mul_right ((joint_min A B φ ψ F a s f ha h k q u).trans_eq g) l

end ClockNetwork.Offset
