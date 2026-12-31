import TorusCanonicalAutonomousEvolve
import TorusCanonicalAutonomousPanel
/-! # A genuine autonomous one-parameter evolution on the whole apparatus -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {C : F →L[ℂ] F} (hc : IsSelfAdjoint C)

theorem bend_derivative (t : ℝ) (x : F) : HasDerivAt (fun s => bend C hc s x)
    ((-Complex.I * ((1/2:ℝ):ℂ)) • C (bend C hc t x)) t :=
  (device C hc).evolve_derivative (1/2) 0 t x

theorem bend_zero (x : F) : bend C hc 0 x = x :=
  (device C hc).evolve_self (1/2) 0 x

theorem bend_add (r t : ℝ) (x : F) :
    bend C hc (r+t) x = bend C hc t (bend C hc r x) := by
  have H : (device C hc).Solves (1/2) Set.univ (fun u => bend C hc (r+u) x) := by
    intro u _
    have he := (bend_derivative hc (r+u) x).scomp u ((hasDerivAt_id' u).const_add r)
    simp only [one_smul] at he
    exact he
  simpa only [add_zero] using ((device C hc).U_unique (1/2) 0 t H).symm

theorem bend_fixed (t : ℝ) {x : F} (hx : C x = 0) : bend C hc t x = x := by
  have H : (device C hc).Solves (1/2) Set.univ (fun _ => x) := by
    intro u _
    rw [TorusUnitary.Path.generator_apply]
    change HasDerivAt _ ((_ : ℂ) • C x) u
    rw [hx,smul_zero]
    exact hasDerivAt_const _ _
  exact (device C hc).U_unique (1/2) 0 t H

variable {φ : Type} [Fintype φ] {D : φ → F →L[ℂ] F}

theorem bend_at (h : ∀ i, IsSelfAdjoint (D i)) (t : ℝ) (x : Deck φ F) (i : φ) :
    bend (stack D) (stack_self h) t x i = bend (D i) (h i) t (x i) := by
  let Q := PiLp.proj 2 (𝕜:=ℝ) (fun _ : φ => F) i
  have H : (device (D i) (h i)).Solves (1/2) Set.univ
      (fun r => bend (stack D) (stack_self h) r x i) := by
    intro r _
    exact Q.hasFDerivAt.comp_hasDerivAt r (bend_derivative (stack_self h) r x)
  simpa only [bend_zero] using ((device (D i) (h i)).U_unique (1/2) 0 t H).symm

#print axioms bend_derivative
#print axioms bend_zero
#print axioms bend_add
#print axioms bend_fixed
#print axioms bend_at

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
