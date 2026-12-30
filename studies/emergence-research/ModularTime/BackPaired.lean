import ModularTime.BackTables

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

variable {A : Detector H} {B : Detector K} {m : ℕ}

/-- Squared return probabilities alone impose analytic dependence of the rival's
weighted amplitudes along any two half paths with the middle word held fixed. -/
theorem detector_paired [FiniteDimensional ℂ H] (a : Regular A.amp m)
    (eq : AllYes A.amp B.amp m) : WeightedAnalytic B.amp m := by
  intro p q c hpq le
  let X := {w : Word // w.length = p.length}
  let x : X → H := fun i => A.state i.val
  let y : X → K := fun i => B.state i.val
  have he (i j : X) : ‖⟪x i,x j⟫_ℂ‖^2 = ‖⟪y i,y j⟫_ℂ‖^2 := by
    rw [show x i = A.state i.val from rfl,show x j = A.state j.val from rfl,
      show y i = B.state i.val from rfl,show y j = B.state j.val from rfl,
      ← A.pair,← B.pair]
    apply eq
    simp only [join_len,i.property,j.property,List.length_nil]
    omega
  obtain ⟨n,u,L,hL⟩ := realization x y B.g he
  let track (r : Path) (h : r.length=p.length) (t : ℝ) : X :=
    ⟨atTime r t,(at_len _ _).trans h⟩
  have hv (r : Path) (h : r.length=p.length) (i) :
      AnalyticLine (fun t => coord x u (track r h t) i) := by
    have hr := a (join (still (u i).val) [] r) (by
      simp only [join_len,still_len,(u i).property,List.length_nil]
      omega)
    simp only [at_join,at_still,show ∀ t, atTime [] t=[] from fun _ => rfl,A.pair] at hr
    exact sq_line hr
  have cr := cross_line L (B.run c) (fun t => coord x u (track q hpq.symm t))
    (fun t => coord x u (track p rfl t)) (hv q hpq.symm) (hv p rfl)
  simp only [hL,track,y,← B.weighted] at cr
  exact cr

end ModularTime.ReturnTest

