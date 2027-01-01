import LapseDressContact

/-! # The current projection uses only finite diagonal samples -/
noncomputable section
namespace ADM.LapseShell.Dressing
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

open Wheeler MovingGauge.Horizontal.Kinetic.Bounded

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A D : Ω → R →ₗ[ℝ] ℝ}
  {d : Cap.Density Ω} {κ β : ℝ}
  {T : Ω → R} {l m : R} (P : Patch l m)

open Dual.Split

theorem offdiag (h : One.Readout u A) (sl : Rows u l)
    (hl : Diagonal u T l κ) (p q : R) :
    2 * realPair (u.velocity l p) (u.F q u.ψ.val) =
      -3/8 * κ * ∫ z, mass u.ψ.val T (l*p*q+l*p*q) z ∂μ := by
  have e := tint h hl (p+q)
  have eq : mass u.ψ.val T (l*p*q+l*p*q) = mass u.ψ.val T (l*(p+q)*(p+q)) -
      mass u.ψ.val T (l*p*p) - mass u.ψ.val T (l*q*q) := by
    rw [show l*(p+q)*(p+q) = l*p*q+l*p*q+l*p*p+l*q*q by ring,
      mass_add _ _ _ (l*q*q),mass_add _ _ _ (l*p*p)]
    abel
  rw [eq,integral_sub' ((hl _).1.sub (hl _).1) (hl _).1,integral_sub' (hl _).1 (hl _).1]
  have add (x y z : Torus.State μ F) : realPair (x+y) z = realPair x z + realPair y z :=
    by simp only [realPair,inner_add_left,Complex.add_re]
  have add' (x y z : Torus.State μ F) : realPair x (y+z) = realPair x y + realPair x z :=
    by simp only [realPair,inner_add_right,Complex.add_re]
  rw [add_velocity h,h.add,add,add',add',velocity_flip h sl q p] at e
  linarith only [e,tint h hl p,tint h hl q]

theorem orthogonal (h : One.Readout u A) (sl : Rows u l) (sm : Rows u m)
    (hl : Diagonal u T l κ) (hm : Diagonal u T m κ) (r : R) :
    ∀ x ∈ Misses u l m, realPair x (u.F r u.ψ.val) = 0 := by
  rintro _ ⟨p,q,hpq,rfl⟩
  have he := offdiag h sm hm p r
  rw [hpq,← offdiag h sl hl q r] at he
  have hsub (x y z : Torus.State μ F) : realPair (x-y) z = realPair x z - realPair y z :=
    by simp only [realPair,inner_sub_left,Complex.sub_re]
  rw [hsub]
  linarith only [he]

theorem split [CompleteSpace F] (h : One.Readout u A) (sl : Rows u l) (sm : Rows u m)
    (hl : Diagonal u T l κ) (hm : Diagonal u T m κ) :
    Separates (remove (Misses u l m)) u l m := by
  refine ⟨fun p => remove_preserves (orthogonal h sl sm hl hm p),?_⟩
  intro p q hpq
  rw [← sub_eq_zero,← map_sub]
  exact remove_kills ⟨p,q,hpq,rfl⟩

#print axioms offdiag
#print axioms orthogonal
#print axioms split

end ADM.LapseShell.Dressing
