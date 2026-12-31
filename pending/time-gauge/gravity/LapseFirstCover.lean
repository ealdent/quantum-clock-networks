import LapseFirstConflict

/-! # A single exceptional set for all active two-lapse patches -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A D : Ω → R →ₗ[ℝ] ℝ}
  {d : Cap.Density Ω} {κ β : ℝ}
  {l m : R} (P : Patch l m)

/-- Pointed form of the localization. Retain the selected centre to
pass from each window separately to a statement about support. -/
theorem centered {i : Fin 3} {x : Point} (hv : nonparallel l m i x)
    (hl : eval x l ≠ 0) : ∃ Q : Patch l m, Q.x = x := by
  let c := (eval x l)⁻¹
  let b := ratio l m c
  let e := cut l c
  have he : eval x e ≠ 0 := by
    have hr : c * eval x l = 1 := inv_mul_cancel₀ hl
    rw [show e = cut l c from rfl,cut_eval,
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*c*eval x l - 1)]
    exact one_ne_zero
  have eq : l*b*e = m*e := cut_ratio l m c
  have hd := ratio_rate b i hv he eq
  refine ⟨⟨b,i,e,c,x,?_,?_,?_,?_⟩,rfl⟩
  · unfold window
    rw [mul_left_comm _ _ e,eq, mul_left_comm m _ e]
  · intro y hy
    rw [window,map_mul] at hy
    exact cut_sign (right_ne_zero_of_mul hy)
  · rw [window,map_mul,map_pow]
    exact mul_ne_zero (pow_ne_zero 2 (speed_ne b i x hd)) he
  · intro h
    rw [h,Derivation.map_one_eq_zero,map_zero] at hd
    exact hd rfl

omit [InnerProductSpace ℂ F] in
theorem cover {x : Torus.State μ F} (hs : ∀ Q : Patch l m, Blank Q d x) :
    ∀ᵐ z ∂μ, x z ≠ 0 → ∀ᵐ y ∂Cap.ν, d.v z y ≠ 0 →
      ∀ i, nonparallel l m i (Cap.loc y) → Cap.sample l y = 0 := by
  let U (Q : Patch l m) := {y : Cap.Cell | Cap.sample Q.w y ≠ 0}
  have op (Q) : IsOpen (U Q) := isOpen_ne_fun (Cap.sample_cont _) continuous_const
  obtain ⟨T,ht,ht'⟩ :=
    TopologicalSpace.isOpen_iUnion_countable U op
  haveI := ht.to_subtype
  filter_upwards [ae_all_iff.mpr fun Q : T => hs Q] with z hz hx
  filter_upwards [ae_all_iff.mpr fun Q : T => hz Q hx] with y hy h i hv
  by_contra he
  obtain ⟨Q,hQ⟩ := centered hv he
  have hm : y ∈ ⋃ R ∈ T, U R := by
    rw [ht']
    refine mem_iUnion.mpr ⟨Q,?_⟩
    change eval (Cap.loc y) Q.w ≠ 0
    rw [← hQ]
    exact Q.sees
  obtain ⟨R,hR,j⟩ := mem_iUnion₂.mp hm
  exact h (hy ⟨R,hR⟩ j)

#print axioms centered
#print axioms cover

end ADM.LapseShell.First
