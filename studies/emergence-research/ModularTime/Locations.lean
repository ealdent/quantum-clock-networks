import ModularTime.Charts
namespace ModularTime.Dates
open MeasureTheory Set Filter Topology Metric Module
open scoped ENNReal NNReal
noncomputable section
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable {n : ℕ}

def axis (F : ℕ → P × ℝ → ℝ) (m : Fin n → ℕ) (x : P × (Fin n → ℝ)) :=
  (x.1,fun i => F (m i) (x.1,x.2 i))

omit [FiniteDimensional ℝ P] in
theorem axis_smooth {F : ℕ → P × ℝ → ℝ} (h : ∀ k, ContDiff ℝ 1 (F k)) (m : Fin n → ℕ) :
    ContDiff ℝ 1 (axis F m) :=
  contDiff_fst.prodMk (contDiff_pi.mpr fun i => (h _).comp
    (contDiff_fst.prodMk ((contDiff_apply ℝ ℝ i).comp contDiff_snd)))

omit [FiniteDimensional ℝ P] in
theorem along {G : P → P} {D : P →L[ℝ] P} {x : P} (h : HasFDerivAt G D x)
    (y : P) (zero : D y = 0) : HasDerivAt (fun s : ℝ => G (x + s • y)) 0 0 := by
  have d : HasDerivAt (fun s : ℝ => x + s • y) y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x
  have q : HasFDerivAt G D (x + (0:ℝ) • y) := by simpa
  exact zero ▸ q.comp_hasDerivAt 0 d

omit [FiniteDimensional ℝ P] in
theorem regular {F : ℕ → P × ℝ → ℝ} (m : Fin n → ℕ) (x : P × (Fin n → ℝ))
    (h : ∀ k, ContDiff ℝ 1 (F k))
    (roots : ∀ i, ∃ a : ℝ, a ≠ 0 ∧ HasDerivAt (fun t => F (m i) (x.1,t)) a (x.2 i)) :
    ∃ D : (P × (Fin n → ℝ)) →L[ℝ] (P × (Fin n → ℝ)), HasStrictFDerivAt (axis F m) D x ∧ Function.Injective D := by
  let D := fderiv ℝ (axis F m) x
  have d : HasStrictFDerivAt (axis F m) D x := (axis_smooth h m).hasStrictFDerivAt le_rfl
  refine ⟨D,d,?_⟩
  change Function.Injective D.toLinearMap
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y e
  have a := along d.hasFDerivAt y e
  have z : y.1 = 0 := by
    have i : HasDerivAt (fun t : ℝ => x.1 + t • y.1) y.1 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y.1).const_add x.1
    have t := (ContinuousLinearMap.fst ℝ P (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt 0 a
    exact i.unique t
  refine Prod.ext z (funext fun i => ?_)
  obtain ⟨r,w,k⟩ := roots i
  let πi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
    (ContinuousLinearMap.snd ℝ P (Fin n → ℝ))
  have t := πi.hasFDerivAt.comp_hasDerivAt 0 a
  have v : HasDerivAt (fun t : ℝ => F (m i) (x.1 + t • y.1,x.2 i + t*y.2 i)) 0 0 := by
    rw [map_zero] at t
    exact t
  simp only [z,smul_zero,add_zero] at v
  have l : HasDerivAt (fun t => x.2 i + t*y.2 i) (y.2 i) (0:ℝ) := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (y.2 i)).const_add (x.2 i)
  have b : HasDerivAt (fun t => F (m i) (x.1,t)) r (x.2 i + 0*y.2 i) := by simpa
  exact (mul_eq_zero.mp ((b.comp (h₂ := fun s => F (m i) (x.1,s)) 0 l).unique v)).resolve_left w

end
end ModularTime.Dates
