import SplitObstruction
import ADMSplit

/-!
# The separated unit-lapse normal leaves the polynomial wave domain

Use the square of the integral of the scalar-square density. Its
potential term is a polynomial. Its kinetic term is twice the displaced
pair already proved to lie outside that domain. The same test wave
works for every allowed interaction and cosmological constant.
-/

noncomputable section
namespace ADM.Quantum.Resonance
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

theorem flat_volume : (g (flat 0)).v = 1 := by
  apply eval_ext
  intro x
  have h := congrArg (eval x) (g_square (flat 0))
  rw [flat_q, map_mul] at h
  have d : det (delta : Tensor R) = 1 := by simp [det, delta]
  rw [d, map_one] at h
  rw [map_one]
  nlinarith [g_positive (flat 0) x]

theorem no_polynomial_one (e : Point) (hd : Distinct 0 e) :
    ¬ ∃ F : Poly L, ∀ y, region.calculus.val y F = probe e 1 y := by
  simpa only [flat_volume] using no_polynomial e (flat 0) hd

def testPoly : Poly L := .mul (.atom square) (.atom square)

def testWave : Wave := region.realWave testPoly

/-- Extract the displaced pair from the first normal action. -/
theorem split_test (e : Point) (y : Q) (U : L) :
    region.splitH y (kernel 1) U testPoly e =
      -(2 * probe e 1 y) + region.calculus.value y U * region.calculus.val y testPoly := by
  rw [Region.splitH, testPoly, Region.split_two, probe, two_mul]
  rfl

theorem no_test_output (e : Point) (hd : Distinct 0 e) (u : Interaction) (Λ : ℝ) :
    ¬ ∃ ψ : Wave, ∀ y, ψ.val y = splitNormal 1 y u Λ e testWave := by
  rintro ⟨ψ,hψ⟩
  obtain ⟨a,b,rfl⟩ := Domain.cases _ ψ
  let U := potentialDensity u Λ 1
  have hr (y : Q) : region.calculus.val y a = region.splitH y (kernel 1) U testPoly e := by
    have h := congrArg Complex.re (hψ y)
    rw [splitNormal, testWave, Region.realWave, Region.splitOperator_wave] at h
    simpa [Domain.wave, Domain.amp, Calculus.val] using h
  apply no_polynomial_one e hd
  refine ⟨.mul (.lit (1/2)) (.add (.mul (.atom U) testPoly) (.mul (.lit (-1)) a)), ?_⟩
  intro y
  change (1/2 : ℝ) * (region.calculus.value y U * region.calculus.val y testPoly +
    -1 * region.calculus.val y a) = _
  rw [hr, split_test]
  ring

private theorem coalesce (e : Point) (h : ¬ Distinct 0 e) (y : Q) (N : R) (U : L)
    (F : Poly L) :
    region.splitH y (kernel N) U F e =
      Poly.ev (region.calculus.value y) (Poly.H (region.normal (kernel N) U).N U F) := by
  have he (x : Point) (f : R) : eval (x + e) f = eval x f := by
    have h' : eval 0 (translate x f) = eval e (translate x f) := by
      by_contra ne
      exact h ⟨_,ne⟩
    rw [eval_translate, eval_translate, zero_add, add_comm e] at h'
    exact h'.symm
  have hf (i : J) : region.splitField y (kernel N) F e i =
      region.splitField y (kernel N) F 0 i := by
    apply eval_ext
    intro x
    rw [Region.splitField_eval, Region.splitField_eval, he, add_zero]
  rw [← region.splitH_zero]
  simp only [Region.splitH, Region.splitKinetic, hf]

theorem coincident_action (e : Point) (h : ¬ Distinct 0 e) (N : R)
    (u : Interaction) (Λ : ℝ) (ψ : Wave) (y : Q) :
    (H u Λ N ψ).val y = splitNormal N y u Λ e ψ := by
  obtain ⟨a,b,rfl⟩ := Domain.cases _ ψ
  rw [H, normal, Calculus.H_wave, splitNormal, Region.splitOperator_wave,
    coalesce e h, coalesce e h]
  rfl

/-- Exact domain criterion. Even an arbitrary map on the old domain
cannot represent the separated normal at every configuration. -/
theorem same_domain_iff (e : Point) (u : Interaction) (Λ : ℝ) :
    (∃ A : Wave → Wave, ∀ ψ y, (A ψ).val y = splitNormal 1 y u Λ e ψ) ↔ ¬ Distinct 0 e :=
  ⟨fun ⟨A,h⟩ hd => no_test_output e hd u Λ ⟨A testWave, h testWave⟩,
    fun h => ⟨H u Λ 1, coincident_action e h 1 u Λ⟩⟩

theorem same_endomorphism_iff (e : Point) (u : Interaction) (Λ : ℝ) :
    (∃ A : Module.End ℂ Wave, ∀ ψ y, (A ψ).val y = splitNormal 1 y u Λ e ψ) ↔
      ¬ Distinct 0 e :=
  ⟨fun ⟨A,h⟩ => (same_domain_iff e u Λ).mp ⟨A,h⟩,
    fun h => ⟨H u Λ 1, coincident_action e h 1 u Λ⟩⟩

theorem no_same_domain_near (u : Interaction) (Λ : ℝ) :
    ∀ᶠ e : Point in 𝓝[≠] 0,
      ¬ ∃ A : Wave → Wave, ∀ ψ y, (A ψ).val y = splitNormal 1 y u Λ e ψ :=
  distinct_near.mono fun e h he =>
    (same_domain_iff e u Λ).mp he (by simpa only [zero_add] using h 0)

#print axioms flat_volume
#print axioms no_polynomial_one
#print axioms split_test
#print axioms no_test_output
#print axioms coincident_action
#print axioms same_domain_iff
#print axioms same_endomorphism_iff
#print axioms no_same_domain_near
end ADM.Quantum.Resonance
