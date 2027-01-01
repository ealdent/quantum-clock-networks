import LapseOneMissing

/-! # The ordinary double commutator rules out every nonzero smooth lapse -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory Torus TorusSpace Quantum
open scoped Real
set_option maxRecDepth 3600
open Cap (Density smear cap charge sample ν Cell)
open LocalHessian (Lattice)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {s : Study R (Torus.State μ F)} {d : Density Ω} {l p e : R} {κ r : ℝ} {k : Lattice}
open Wheeler
variable {u : Cap.Ensemble Ω} {x : Point}
/-- A common operator domain for all powers implies the weaker form
hypothesis, by taking its actual real matrix elements. -/
theorem Law.of_orbit (O : Orbit s l p (evalCap u p) (source u s.ψ.val l p κ)) :
    Law s u l κ p := ⟨O.weak⟩

/-- One symmetric normal on a smooth positive ensemble. There is no
[H,H] test, diffeomorphism action, continuity in the lapse, law for the
momenta, or moment assumption on the metric distribution. -/
theorem single_normal [CompleteSpace F] (h : Acts s u) (hs : Sym s l) (hx : s.ψ.val ≠ 0)
    (hκ : κ ≠ 0) (hw : ∀ p, (∀ y, |eval y p| ≤ 1) → Law s u l κ p) : l = 0 := by
  apply eval_ext
  intro x
  rw [map_zero]
  by_contra hl
  have hk : (1 : Lattice) ≠ 0 := one_ne_zero
  obtain ⟨e,r,he,_,n,hbad⟩ := missing h hs hx hl hκ hk
  exact hbad.elim (fun hh => hh (hw _ (window_small (cosRay_le 1) he.small n)))
    (fun hh => hh (hw _ (window_small (sinRay_le 1) he.small n)))

theorem operator_no_go [CompleteSpace F] (h : Acts s u)
    (hs : ∀ y v : s.D, realPair (s.H l y) v.val = realPair y.val (s.H l v))
    (hx : s.ψ.val ≠ 0) (hκ : κ ≠ 0)
    (hw : ∀ p, Nonempty (Orbit s l p (evalCap u p) (source u s.ψ.val l p κ))) : l = 0 :=
  single_normal h (fun p y => hs ⟨_,s.keeps p⟩ y) hx hκ
    (fun p _ => (hw p).elim Law.of_orbit)
#print axioms Law.of_orbit
#print axioms single_normal
#print axioms operator_no_go

end ADM.LapseShell.One
