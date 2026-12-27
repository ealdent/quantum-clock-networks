import Formal.ClockSelectorHamiltonian

/-!
The code has no hidden degrees of freedom. Once every cell
passes its mode projection, the entire vector can be recovered
from its string coefficients. We prove this without truncating
the cell Hilbert space or assuming completeness of two modes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {m : ℕ}

open scoped ComplexConjugate
variable (C : Family Bool Y) (u : ArraySpace m Y → ℂ)
def InCode := ∀ i, onSite (accept C) i u = u

theorem eliminate (s : Finset (Fin m)) (h : InCode C u)
    (z : ∀ a, dot (string C a) u = 0) (v : Fin m → Y → ℂ)
    (k : ∀ i, i ∉ s → ∃ b, v i = C.vec b) :
    dot (tensor v) u = 0 := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    choose a ha using fun i => k i (notMem_empty _)
    rw [show v = fun i => C.vec (a i) from funext ha]
    exact z a
  | @insert i s hi ih =>
    have aux (b : Bool) : dot (tensor (Function.update v i (C.vec b))) u = 0 := by
      apply ih
      intro j e
      by_cases p : j = i
      · subst j; exact ⟨b,Function.update_self ..⟩
      rw [Function.update_of_ne p]
      exact k j (by simp [p,e])
    rw [← h i,onSite_sym _ (accept_sym C) i,at_coordinate]
    let w (b : Bool) := tensor (Function.update v i (C.vec b))
    have t : tensor (Function.update v i (accept C (v i))) =
        dot (C.vec false) (v i) • w false + dot (C.vec true) (v i) • w true := by
      funext x
      simp only [w,replace,Pi.add_apply,Pi.smul_apply,smul_eq_mul,accept,bit,
        LinearMap.add_apply,outer_apply]
      ring
    rw [t,← dual u (_+_),dot_add_r,dot_scale_r,dot_scale_r,← dual (w false) u,
      ← dual (w true) u]
    simp [w,aux]

theorem complete (h : InCode C u) (z : ∀ a, dot (string C a) u = 0) : u = 0 := by
  funext x
  let v := fun i => Meter.ket (x i)
  have k : tensor v = Meter.ket x := by
    funext y
    by_cases p : x = y
    · simp [v,tensor,p,Meter.ket]
    obtain ⟨i,e⟩ := Function.ne_iff.mp p
    rw [show Meter.ket x y = 0 from if_neg p]
    exact prod_eq_zero (mem_univ i) (show v i (y i) = 0 from if_neg e)
  have l := eliminate C u univ h z v (by simp)
  rw [k] at l
  simpa [dot,Meter.ket] using l

theorem reconstruct (h : InCode C u) :
    u = expand (basis C m).vec ((basis C m).coefficients u) := by
  apply sub_eq_zero.mp
  apply complete C
  · intro i
    rw [map_sub,h i,expand_eq,map_sum]
    congr 1
    exact sum_congr rfl fun a _ => by rw [map_smul]; simp only [basis,accepted]
  intro a
  rw [dot_sub_r]
  change dot ((basis C m).vec a) u - dot ((basis C m).vec a) _ = 0
  rw [Family.component]; exact sub_self _

theorem parseval (h : InCode C u) :
    weight u = weight ((basis C m).coefficients u) := by
  apply Complex.ofReal_injective
  rw [← dot_self,← dot_self]
  exact (congrArg (fun v => dot v v) (reconstruct C u h)).trans (Family.coordinates ..)

end ClockNetwork.Selection
