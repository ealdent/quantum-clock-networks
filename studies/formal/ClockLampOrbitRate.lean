import Formal.ClockLampOrbitSelect

/-!
A finite transfer with an explicit error bound. Keep only a
subset of the visited and correction times, all strictly before
the chosen cutoff.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrbit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame PhaseCode FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
open Onset Past
variable {A B : Type} [Fintype A] [Fintype B] {a ε z : ℝ} {p : Pattern A (Fin 28)} {r : A → ℝ}
variable (u v : Fin 5 → ℂ)

def Small (R : Rule levels a A) (z : ℝ) :=
  Fintype.card A ≤ 745 ∧ Function.Injective R.time ∧ ∀ i, R.time i < z

def charge := cost u ^ 2 + cost v ^ 2 + 1491 * LampLimit.edge u v

theorem charge_nn : 0 ≤ charge u v := by
  unfold charge LampLimit.edge
  positivity

theorem quantitative (h : a ≠ 0) (q : p.Complete) (r' : Reachable a p)
    (k : weight v = weight u) (z : ℝ) (b : 0 < ε) :
    ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A),
      Small R z ∧ LampOrbit.gain p u v ≤ advantage (restrict R) u v + ε * charge u v := by
  obtain ⟨r,f,d⟩ := visits r' b z
  obtain ⟨B,y,T,m⟩ := ancient (beats a) z
  let E := exactRule T p r h q d b
  have e : ∀ i, E.time i < z := by
    rintro (i|i)
    · exact f i
    exact m i
  obtain ⟨Y,j,R,l,s,x,w⟩ := sparse_rule E (value u v a)
  rw [← score,← score] at w
  refine ⟨Y,j,R,⟨x,l,?_⟩,?_⟩
  · intro i
    obtain ⟨t,o⟩ := s i
    exact o ▸ e t
  have t := (retained u v T h q d b).trans w
  rw [share,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)] at t
  have n := mul_le_mul_of_nonneg_left (LampLimit.limit (restrict R) u v k) b.le
  unfold charge
  linarith only [n,t,stability u v d]

theorem approximate (h : a ≠ 0) (q : p.Complete) (r' : Reachable a p)
    (k : weight v = weight u) (z : ℝ) (b : 0 < ε) :
    ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A),
      Small R z ∧ LampOrbit.gain p u v < advantage (restrict R) u v + ε := by
  have m := charge_nn u v
  have j : 0 < charge u v+1 := by linarith
  obtain ⟨Y,y,R,g,n⟩ := quantitative u v h q r' k z (div_pos b j)
  refine ⟨Y,y,R,g,n.trans_lt (add_lt_add_left ?_ _)⟩
  rw [div_mul_eq_mul_div,div_lt_iff₀ j]
  linarith

end ClockNetwork.LampOrbit
