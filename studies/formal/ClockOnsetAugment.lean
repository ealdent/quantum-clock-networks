import Formal.ClockOnsetLimits
import Formal.ClockDensityResult

/-!
Preserve both Fourier moments and the mass of every requested
time. Carathéodory compression costs one extra real coordinate
per protected time, even if some of the incoming labels coincide.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial
variable {G J A : Type} [Fintype G] [Fintype J] [Fintype A]
variable (ω : G → ℝ) (τ : J → ℝ)

def features (t : ℝ) : (G → ℂ) × (J → ℝ) :=
  (FiniteDial.point ω t,fun j => if t=τ j then 1 else 0)

theorem compress (time w : A → ℝ) (p : ∀ i, 0 < w i) (m : ∑ i, w i = 1) :
    ∃ (Y : Type) (_ : Fintype Y) (r u : Y → ℝ), Function.Injective r ∧
      (∀ i, r i ∈ Set.range time) ∧ (∀ i, 0 < u i) ∧ (∑ i, u i = 1) ∧
      Fintype.card Y ≤ 2*Fintype.card G+Fintype.card J+1 ∧
      ∑ i, u i • features ω τ (r i) = ∑ i, w i • features ω τ (time i) := by
  have e : ∑ i, w i • features ω τ (time i) ∈
      convexHull ℝ (features ω τ '' Set.range time) := by
    apply (convex_convexHull ℝ _).sum_mem (fun i _ => (p i).le) m
    exact fun i _ => subset_convexHull ℝ _ ⟨time i,Set.mem_range_self i,rfl⟩
  obtain ⟨Y,f,z,u,d,c,q,h,b⟩ := eq_pos_convex_span_of_mem_convexHull e
  have a (i : Y) : ∃ t ∈ Set.range time, features ω τ t = z i :=
    d (Set.mem_range_self i)
  choose r v g using a
  refine ⟨Y,f,r,u,?_,v,q,h,?_,?_⟩
  · intro i j l
    exact c.injective ((g i).symm.trans ((congrArg (features ω τ) l).trans (g j)))
  · have x := c.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype ℝ (M:=fun _ : G => ℂ)] at x
    simpa [Complex.finrank_real_complex,mul_comm] using x
  simp only [g,b]

end ClockNetwork.Onset
