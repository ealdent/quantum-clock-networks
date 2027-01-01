import SliceKernel
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Physical sections modulo the component kernel -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : Frame} {S : Finset X} {A : Surface} {F H : Surface → E}
  {Y Z : ℝ → Surface} {U W : Surface → Surface}
  {N M : X → ℝ} {B C : X → X}

variable {h : ℝ} {Φ : ↥(domain f S E)} {d : Surface}

theorem Good.near_line (hg : Good f S A) (hd : Regular S V d) :
    ∀ᶠ r in 𝓝 (0:ℝ), Step f S (line A d r) A := by
  have hp := Plot.line hg.regular hd 0
  have hu := hp.eventually_plot.and (hp.eventually_good (by simpa using hg))
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hu
  filter_upwards [Metric.ball_mem_nhds 0 hε] with r hr
  exact ⟨line A d,r,0,rfl,by simp,
    fun _ hs => he ((Real.dist_right_le_of_mem_uIcc hs).trans_lt hr)⟩

theorem Solution.iff_connected (hh : h ≠ 0) :
    Solution h Φ ↔ ∀ {A D}, Connected f S A D → Φ.val A = Φ.val D := by
  refine ⟨fun hs _ _ => hs.connected hh,?_⟩
  intro he
  apply (Solution.iff_vary hh).mpr
  intro A d hg hd
  have hc : (fun r => Φ.val (line A d r)) =ᶠ[𝓝 (0:ℝ)] fun _ => Φ.val A :=
    (hg.near_line hd).mono fun _ hs => he (.rel _ _ hs)
  exact (hc.deriv_eq).trans (by rw [deriv_const'])

/-- All simultaneous solutions, before removing sections that vanish on
the component of the marked surface. -/
def solutions (f : Frame) (S : Finset X) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] (h : ℝ) : Submodule ℂ ↥(domain f S E) where
  carrier := {Φ | Solution h Φ}
  zero_mem' := fun {_ _} _ _ => map_zero _
  add_mem' {a b} ha hb := fun {_ _} hn hw => by rw [map_add,ha hn hw,hb hn hw,add_zero]
  smul_mem' c _ ha := fun {_ _} hn hw => by rw [map_smul,ha hn hw,smul_zero]

def evaluate (f : Frame) (S : Finset X) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : ℝ) (A : Surface) : ↥(solutions f S E h) →ₗ[ℂ] E :=
  (atSurface f S E A).comp (solutions f S E h).subtype

theorem evaluate_onto (f : Frame) (S : Finset X) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] (h : ℝ) (A : Surface) : Function.Surjective (evaluate f S E h A) :=
  fun v => ⟨⟨⟨fun _ => v,Test.const _ _ v⟩,Solution.constant _ _ _ _⟩,rfl⟩

/-- Quotient by equality on the marked component. Its physical inner product
is pulled back from the fiber by this linear equivalence. -/
def physical (f : Frame) (S : Finset X) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : ℝ) (A : Surface) :=
  LinearMap.quotKerEquivOfSurjective (R := ℂ) (M := ↥(solutions f S E h)) (M₂ := E)
    (evaluate f S E h A) (evaluate_onto f S E h A)

theorem null_on_component (hh : h ≠ 0) (u : ↥(solutions f S E h)) :
    u ∈ LinearMap.ker (evaluate f S E h A) ↔ ∀ D, Connected f S A D → u.val.val D = 0 := by
  have hs : Solution h u.val := u.property
  change u.val.val A = 0 ↔ _
  exact ⟨fun he D hd => (hs.connected hh hd).symm.trans he,fun he => he A (.refl A)⟩
#print axioms Good.near_line
#print axioms Solution.iff_connected
#print axioms evaluate_onto
#print axioms physical
#print axioms null_on_component

end ADM.Slice
