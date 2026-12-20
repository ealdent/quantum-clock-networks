import Formal.ClockOrbitReadClick

/-!
Normalize each amplitude to half of its line projector.
This gives a physical three-outcome measurement and
identifies its zero events on arbitrary product inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrbitRead
open Readout Resonance Register Offset Apparatus Grouped

open CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

theorem symmetry (L : Form Z) : SymmetricOp (click L) := by
  intro u v
  rw [form,← dual v,form,map_mul,map_mul,Complex.conj_ofReal,
    starRingEnd_self_apply]
  ring

theorem half (L : Form Z) (u : Z → ℂ) :
    mean (click L) u ∈ Set.Icc (0:ℝ) (weight u/2) := by
  rw [average]
  refine ⟨mul_nonneg (positive _).le (Complex.normSq_nonneg _),?_⟩
  have b := Readout.cauchy (vector L) u
  rw [represent] at b
  have p : 0 ≤ size L := sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have w : 0 ≤ weight u := sum_nonneg fun _ _ => Complex.normSq_nonneg _
  apply (mul_le_mul_of_nonneg_left b (positive L).le).trans
  change factor L * (size L * weight u) ≤ weight u / 2
  rw [factor]
  split
  next h => rw [h,zero_mul,mul_zero];positivity
  next h =>
    have s := lt_of_le_of_ne p (Ne.symm h)
    exact le_of_eq (by field_simp)

theorem effect (L : Form Z) : Effect (click L) := by
  refine ⟨symmetry L,fun u => (half L u).1,fun u => ?_⟩
  have e := half L u
  linarith [e.1,e.2]

theorem device (L : Bool → Form Z) : Abstain.Device (fun f => click (L f)) := by
  have a (u : Z → ℂ) : mean (click (L true) + click (L false)) u =
      mean (click (L true)) u + mean (click (L false)) u := by
    rw [mean,LinearMap.add_apply,dot_add_r,Complex.add_re];rfl
  refine ⟨fun _ => effect _,?_,fun u => ?_,fun u => ?_⟩
  · intro u v
    rw [LinearMap.add_apply,LinearMap.add_apply,dot_add_r,← dual v,dot_add_r,
      map_add,dual,dual,symmetry,symmetry]
  · rw [a]
    exact add_nonneg (half _ _).1 (half _ _).1
  rw [a]
  linarith [(half (L true) u).2,(half (L false) u).2]

theorem zero (h : State ρ) (g : Batch.Unit p) (L : Form (I → Z)) :
    probability (click L) (input ρ p) = 0 ↔ ∀ v, L (emit p (columns ρ v)) = 0 := by
  simp only [Batch.zero h g (effect L),kernel]

theorem possible (h : State ρ) (g : Batch.Unit p) (L : Form (I → Z)) :
    0 < probability (click L) (input ρ p) ↔ ∃ v, L (emit p (columns ρ v)) ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (Frozen.interval (prepared h g).positive (effect L)).1,
    ne_comm,Ne,zero h g,not_forall]

end ClockNetwork.OrbitRead
