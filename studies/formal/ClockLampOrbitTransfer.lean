import Formal.ClockLampOrbitRate

/-!
On the five occupied bands the free phase problem and the
physical time problem have exactly the same upper bounds.
This holds even for arbitrary vectors of equal squared length.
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

def available (a z : ℝ) : Set ℝ :=
  {s | ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A),
    Small R z ∧ advantage (restrict R) u v = s}

theorem subset (a z : ℝ) :
    available u v a z ⊆ LampFrame.possible u v := by
  rintro _ ⟨Y,m,R,_,rfl⟩
  let q : Pattern Y (Fin 5) := {
    toDraw := ⟨R.prob,R.positive,R.total⟩
    z := fun k => LampLimit.dial five a (R.time k)
    unit := fun k i => by rw [Complex.normSq_eq_norm_sq,LampLimit.dial,mod_one,one_pow] }
  refine ⟨Y,m,q,?_,rfl⟩
  intro i j d
  exact (impulse (restrict R) i j).trans (if_neg d)

theorem transfer (h : a ≠ 0) (k : weight v = weight u) (z : ℝ) (b : 0 < ε)
    {s : ℝ} (m : s ∈ LampFrame.possible u v) :
    ∃ x ∈ available u v a z, s < x + ε := by
  obtain ⟨Y,f,q,l,rfl⟩ := m
  obtain ⟨B,y,R,_⟩ := ancient book 0
  obtain ⟨A,w,T,r,g⟩ := approximate u v h (LampOrbit.all q R l) (usable q R h) k z b
  rw [unchanged] at g
  exact ⟨_,⟨A,w,T,r,rfl⟩,g⟩

theorem equivalent (h : a ≠ 0) (k : weight v = weight u) (z : ℝ) :
    upperBounds (available u v a z) = upperBounds (LampFrame.possible u v) := by
  ext x
  refine ⟨?_,fun m y j => m (subset u v a z j)⟩
  intro m s q
  by_contra! t
  obtain ⟨r,e,g⟩ := transfer u v h k z (sub_pos.mpr t) q
  linarith [m e]

theorem supremum (h : a ≠ 0) (k : weight v = weight u) (z : ℝ) {s : ℝ}
    (m : IsGreatest (LampFrame.possible u v) s) :
    IsLUB (available u v a z) s := by
  change IsLeast (upperBounds _) _
  rw [equivalent _ _ h k]
  exact m.isLUB

end ClockNetwork.LampOrbit
