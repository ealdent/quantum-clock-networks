import SliceProbability

/-! # Sharp minimax risk for any fixed finite geometric measurement -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open MeasureTheory Pair
open Quantum.TorusUnitary (Path)
attribute [local instance] Quantum.TorusUnitary.Path.realE

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {G : Pair.Field E} {g : ℝ → X → Block E} {A : Path E} {Y : Op E}
  {t h r s : ℝ}

open Finset
variable {ι : Type*} [Fintype ι] {P : ι → Op E} {x : E} {p q : ℝ}

theorem GeometricPOVM.lower (hp : GeometricPOVM A h P r t) (hh : 0 < h)
    (hx : ‖x‖ = 1) (d : ι → ℝ) (p q : ℝ) :
    ((q-p)/2)^2 ≤ max (risk A h P x d r p) (risk A h P x d t q) := by
  have hn : 0 ≤ risk A h P x d r ((p+q)/2) :=
    sum_nonneg fun i _ => mul_nonneg (hp.positive i _) (sq_nonneg _)
  have he := hp.excess hh hx d p q
  linarith [le_max_left (risk A h P x d r p) (risk A h P x d t q),
    le_max_right (risk A h P x d r p) (risk A h P x d t q)]

theorem GeometricPOVM.midpoint (hp : GeometricPOVM A h P r t)
    (hx : ‖x‖ = 1) (s : ℝ) {z : ℝ} (hz : z ∈ Set.uIcc p q) :
    risk A h P x (fun _ => (p+q)/2) s z ≤ ((q-p)/2)^2 := by
  rw [risk,← sum_mul,hp.normal hx,one_mul]
  rcases mem_uIcc.mp hz with ⟨h1,h2⟩|⟨h1,h2⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

/-- A two-point lower bound and its matching uniform upper bound. The
unknown may be time or any fixed monotone function of it. -/
theorem GeometricPOVM.minimax (hp : GeometricPOVM A h P r t) (hh : 0 < h)
    (hx : ‖x‖ = 1) {z : ℝ → ℝ} (hz : ∀ s ∈ Set.uIcc r t, z s ∈ Set.uIcc (z r) (z t)) :
    IsLeast {C : ℝ | ∃ d : ι → ℝ, ∀ s ∈ Set.uIcc r t, risk A h P x d s (z s) ≤ C}
      (((z t - z r)/2)^2) := by
  refine ⟨⟨fun _ => (z r+z t)/2,fun s hs => hp.midpoint hx s (hz s hs)⟩,?_⟩
  rintro _ ⟨d,hd⟩
  exact (hp.lower hh hx d (z r) (z t)).trans
    (max_le (hd r left_mem_uIcc) (hd t right_mem_uIcc))

theorem GeometricPOVM.clock (hp : GeometricPOVM A h P (-t) t) (hh : 0 < h)
    (hx : ‖x‖ = 1) :
    IsLeast {C : ℝ | ∃ d : ι → ℝ, ∀ s ∈ Set.uIcc (-t) t, risk A h P x d s s ≤ C}
      (t^2) := by
  simpa only [show (t - -t)/2 = t by ring] using hp.minimax hh hx (z:=fun v => v) (fun _ hs => hs)
#print axioms GeometricPOVM.lower
#print axioms GeometricPOVM.midpoint
#print axioms GeometricPOVM.minimax
#print axioms GeometricPOVM.clock

end ADM.Slice
