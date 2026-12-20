import Formal.ClockPhaseAccuracyFidelity

/-!
Multiplying every coordinate by a phase rotates a
density matrix by diagonal conjugation. Its classical
affinity with the original measurement outcomes is at
least the minimum real part of the applied phases.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseAccuracy
open Readout Resonance Register Offset Apparatus Grouped

open Real
open BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}
open ToneRead (spin signed)
variable {u : Z → ℂ} {e : Z → ℂ} {α β γ x y : ℝ}
variable {G : Z → ℝ} {a : I → ℝ} {δ : ℝ} {n : ℕ}


omit [Fintype Z] in
theorem rotate_sum (d : Z → ℂ) (u : I → Z → ℂ) :
    rotate d (∑ k, ray (u k)) = ∑ k, ray (d * u k) := by
  ext i j : 1
  simp only [rotate,Matrix.sum_apply,ray,Matrix.vecMulVec_apply,Pi.star_apply,
    Complex.star_def,Pi.mul_apply,map_mul,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem overlap (d u : Z → ℂ) :
    (dot u (d*u)).re = ∑ i, (d i).re * Complex.normSq (u i) := by
  rw [dot,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.mul_apply,mul_left_comm,← Complex.normSq_eq_conj_mul_self,Complex.re_mul_ofReal]

theorem bound (g : Effect T) (h : State ρ) (p : UnitPhases d) (r : ∀ i, α ≤ (d i).re) :
    α ≤ DualTone.affinity (probability T ρ) (probability T (rotate d ρ)) := by
  obtain ⟨u,a⟩ := ProgramPacking.rays h.positive
  have b := ExchangeRead.rotate_state h p
  have e : rotate d ρ = ∑ k, ray (d * u k) := by rw [a,rotate_sum]
  refine le_trans ?_ (ensemble g u (fun k => d * u k) h b a e)
  have m : ∑ k, weight (u k) = 1 := mass (a ▸ h)
  calc
    α = ∑ k, α * weight (u k) := by rw [← mul_sum,m,mul_one]
    _ ≤ _ := by
      refine sum_le_sum fun k _ => ?_
      rw [overlap,weight,mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (r i) (Complex.normSq_nonneg _)

def twist (F : Z → ℝ) (i : Z) := spin (F i)

omit [Fintype Z] in
theorem unit (F : Z → ℝ) : UnitPhases (twist F) := fun _ => ToneRead.unit _

theorem arc (g : Effect T) (h : State ρ) (k : δ ≤ π) (u : ∀ i, |F i| ≤ δ) :
    cos δ ≤ DualTone.affinity (probability T ρ) (probability T (rotate (twist F) ρ)) := by
  apply bound g h (unit F)
  intro i
  rw [twist,(ToneRead.components _).1,← cos_abs (F i)]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) k (u i)

end ClockNetwork.PhaseAccuracy
