import SliceSymbolTests

/-! # First-order deformation closure at a slice

Real coordinate tests have a zero first jet at the selected surface. The
algebraic obstruction applies off the spatial diagonal. Only strong continuity
is needed to bring one normal coefficient back to the diagonal.
-/
noncomputable section
namespace ADM.Slice.Symbol

open Filter Set
open scoped Topology

/-- Degenerate lapse data miss the mixed obstruction even when the normal
coefficients fail to commute. This includes all proportional lapse pairs. -/
theorem first_of_det_zero {Ω E : Type*} [AddCommGroup E] [Module ℂ E]
    {D : Submodule ℂ (Ω → E)} {p q : Ω → ℂ} {hp : Stable D p} {hq : Stable D q}
    {H K : Module.End ℂ D} {A B : Ω → Module.End ℂ E}
    {h : ℝ} {N M : X → ℝ} {x y : X}
    (hd : det N M x y = 0)
    (hH : Rule H hp hq h N x y A B) (hK : Rule K hp hq h M x y A B) :
    FirstOrder (br H K) (mult hp) (mult hq) := by
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  funext o
  change evaluation D o (br (br (br H K) (mult hp)) (mult hq) w) = 0
  rw [two_point_bracket (hH.normal o) (hK.normal o), hd, Complex.ofReal_zero,
      mul_zero, zero_smul]

/-- A genuine first derivative in any normed chart of embeddings whose two
evaluation maps are differentiable. No coordinate differentiability of the
normal coefficients enters the mixed-symbol formula. -/
theorem test_flat {Ω E : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {χ : Ω → Surface} {o : Ω} {x y : X}
    {μ ν : V →L[ℝ] ℝ} {D : Submodule ℂ (Ω → E)}
    (hp : Stable D (coord χ o x μ)) (hq : Stable D (coord χ o y ν))
    (v : E) (hv : (fun _ : Ω => v) ∈ D)
    (hx : DifferentiableAt ℝ (fun u => χ u x) o)
    (hy : DifferentiableAt ℝ (fun u => χ u y) o) :
    (testSection hp hq v hv).val o = 0 ∧ HasFDerivAt (testSection hp hq v hv).val (0 : Ω →L[ℝ] E) o := by
  constructor
  · simp [section_apply, coord]
  have hp' : DifferentiableAt ℝ (coord χ o x μ) o :=
    Complex.ofRealCLM.differentiableAt.comp o
      ((μ.differentiableAt.comp o hx).sub_const _)
  have hq' : DifferentiableAt ℝ (coord χ o y ν) o :=
    Complex.ofRealCLM.differentiableAt.comp o
      ((ν.differentiableAt.comp o hy).sub_const _)
  have hh : HasFDerivAt (fun u => coord χ o x μ u * coord χ o y ν u) (0 : Ω →L[ℝ] ℂ) o := by
    convert hp'.hasFDerivAt.mul hq'.hasFDerivAt using 1
    ext z
    simp [coord]
  rw [show (testSection hp hq v hv).val =
      (fun u => (coord χ o x μ u * coord χ o y ν u) • v) from
      funext (section_apply hp hq v hv)]
  convert hh.smul_const v using 1
  ext z
  simp

theorem separated_near {x y : X} (h : ¬ Separated x y) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Separated x (y + t • (1 : X)) := by
  have hn : ∃ n : ℤ, (n : ℝ) * (2 * Real.pi) = x 0 - y 0 :=
    by_contra fun hn => h ⟨0, hn⟩
  obtain ⟨n, hn⟩ := hn
  filter_upwards [Ioc_mem_nhdsGT Real.pi_pos] with t ht
  refine ⟨0, ?_⟩
  rw [← Real.cos_eq_one_iff, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      ← sub_sub, ← hn, Real.cos_int_mul_two_pi_sub]
  have lt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ht.2 ht.1
  exact ne_of_lt (by simpa using lt)

/-- Separated-pair commutation extends to every pair, including coinciding
points modulo the periods. Just the second family needs to be strongly
continuous at the requested point. -/
theorem extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : E →L[ℂ] E} {b : X → E →L[ℂ] E} {x y : X}
    (hb : ∀ v, ContinuousAt (fun z => b z v) y)
    (h : ∀ z, Separated x z → a * b z = b z * a) :
    a * b y = b y * a := by
  by_cases hs : Separated x y
  · exact h y hs
  have ht : Tendsto (fun t : ℝ => y + t • (1 : X)) (𝓝[>] 0) (𝓝 y) := by
    simpa using ((continuous_const.add (continuous_id.smul (continuous_const (y := (1 : X)))) :
      Continuous (fun t : ℝ => y + t • (1 : X))).continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  ext v
  have h1 := a.continuous.continuousAt.tendsto.comp ((hb v).tendsto.comp ht)
  have h2 := (hb (a v)).tendsto.comp ht
  refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
  filter_upwards [separated_near hs] with t hsep
  exact DFunLike.congr_fun (h _ hsep) v

#print axioms first_of_det_zero
#print axioms test_flat
#print axioms extend
end ADM.Slice.Symbol
