import Formal.ClockOnsetInterval

/-!
Work with a common frequency support. Repeated modes, cancellations
and vanishing coefficients require no minimality assumption.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

variable {Λ Δ : Finset ℝ} {f g : ℝ → ℂ}

def Modes (Λ : Finset ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ c : ℝ → ℂ, ∀ t, f t = signal Λ id c t

theorem Modes.zero (Λ : Finset ℝ) : Modes Λ (fun _ => 0) :=
  ⟨0,fun _ => by simp [signal]⟩

theorem Modes.single (c : ℂ) {x : ℝ} (h : x ∈ Λ) :
    Modes Λ (fun t => c * rotation x t) := by
  refine ⟨fun y => if y=x then c else 0,fun t => ?_⟩
  simp [signal,ite_mul,h]

theorem Modes.join (a : Modes Λ f) (b : Modes Λ g) : Modes Λ (fun t => f t + g t) := by
  obtain ⟨v,p⟩ := a
  obtain ⟨w,q⟩ := b
  exact ⟨v+w,fun t => by simp [signal,p,q,add_mul,sum_add_distrib]⟩

theorem Modes.minus (a : Modes Λ f) (b : Modes Λ g) : Modes Λ (fun t => f t - g t) := by
  obtain ⟨v,p⟩ := a
  obtain ⟨w,q⟩ := b
  exact ⟨v-w,fun t => by simp [signal,p,q,sub_mul,sum_sub_distrib]⟩

theorem Modes.total {Y : Type} (S : Finset Y) (v : Y → ℝ → ℂ) (a : ∀ i ∈ S, Modes Λ (v i)) :
    Modes Λ (fun t => ∑ i ∈ S, v i t) := by
  induction S using Finset.induction_on with
  | empty => simpa using Modes.zero Λ
  | @insert j S d ih =>
    simp only [sum_insert d]
    exact (a j (mem_insert_self ..)).join (ih (fun i p => a i (mem_insert_of_mem p)))

theorem Modes.more (a : Modes Λ f) (j : Λ ⊆ Δ) : Modes Δ f := by
  obtain ⟨v,p⟩ := a
  rw [show f = fun t => signal Λ id v t from funext p]
  exact Modes.total Λ (fun y t => v y * rotation y t) fun y d => Modes.single _ (j d)

theorem Modes.unique (a : Modes Λ f) {x y : ℝ} (j : x < y)
    (b : ∀ t ∈ Set.Icc x y, f t = 0) (t : ℝ) : f t = 0 := by
  obtain ⟨c,p⟩ := a
  rw [p]
  exact vanish Λ id c j (fun s v => (p s).symm.trans (b s v)) t

end ClockNetwork.Onset
