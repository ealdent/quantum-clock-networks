import SlicePair
import SliceDirection

/-! # Identifying spacetime coordinate covectors and raising their indices -/
noncomputable section
namespace ADM.Slice.Dual

open Filter Set
open scoped Topology ContDiff Classical
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

variable {f : Frame} {z : Jet} {p : V} {S : Finset X} {A : Surface} {x : X} {t : ℝ}

/-- Which events belong to at least one admissible immersion jet. -/
def Covered (f : Frame) (p : V) := ∃ L : J, (p,L) ∈ f.dom

theorem covered_of_jet (hz : z ∈ f.dom) : Covered f z.1 := ⟨z.2, hz⟩

theorem covered_open (f : Frame) : IsOpen {p | Covered f p} := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨L,hL⟩
  have h : Continuous (fun q : V => (q,L)) := continuous_id.prodMk continuous_const
  exact (h.continuousAt.eventually (f.isOpen.eventually_mem hL)).mono
    fun _ hq => ⟨L, hq⟩

/-- Raising spacetime indices is possible at a covered event because the
normal and tangents already separate vectors there. -/
theorem invertible (hp : Covered f p) : (f.g p).IsInvertible := by
  obtain ⟨L, hL⟩ := hp
  let B := (f.g p).toLinearMap
  have hi : Function.Injective B := by
    intro v w he
    apply f.pair_ext hL
    · exact DFunLike.congr_fun he _
    · exact fun _ => DFunLike.congr_fun he _
  have hd : Module.finrank ℝ V = Module.finrank ℝ (V →L[ℝ] ℝ) := by
    let e : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    rw [← e.finrank_eq, Module.finrank_linearMap_self]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B) hd).mp hi
  exact ⟨(LinearEquiv.ofBijective B ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

theorem lower_raise (hp : Covered f p) (l : V →L[ℝ] ℝ) :
    f.g p ((f.g p).inverse l) = l :=
  (((invertible hp).inverse_apply_eq).mp rfl).symm

theorem raise_lower (hp : Covered f p) (v : V) :
    (f.g p).inverse (f.g p v) = v :=
  ((invertible hp).inverse_apply_eq).mpr rfl

/-- A conormal is raised to minus its normal component times the unit normal.
This formula holds at any admissible jet, independently of which jet was
used to certify the inverse. -/
theorem raise_conormal (hz : z ∈ f.dom) {l : V →L[ℝ] ℝ}
    (hl : ∀ v, l (z.2 v) = 0) :
    (f.g z.1).inverse l = (-l (f.n z)) • f.n z := by
  have he : l.comp z.2 = 0 := ContinuousLinearMap.ext hl
  have hs := f.split_formula hz ((f.g z.1).inverse l)
  rwa [lower_raise (covered_of_jet hz), he, map_zero, map_zero, add_zero] at hs

/-- Coordinate pairing between a list of four covector components and a
spacetime vector. This is auxiliary notation, independent of the metric. -/
def row : V →L[ℝ] V →L[ℝ] ℝ :=
  ∑ i, (Pair.component i).smulRight (Pair.component i)

theorem row_apply (u v : V) :
    row u v = ∑ i, Pair.component i u * Pair.component i v := by
  simp only [row, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem row_symm (u v : V) : row u v = row v u := by
  simp only [row_apply, mul_comm]

theorem component_axis (i j : TiltIndex) :
    Pair.component i (tiltAxis j) = if i = j then 1 else 0 := by
  cases i <;> cases j <;> simp [Pair.component_time, Pair.component_space, tiltAxis,
    Pi.single_apply, eq_comm]

theorem row_axis (i : TiltIndex) : row (tiltAxis i) = Pair.component i := by
  apply ContinuousLinearMap.ext
  intro v
  simp [row_apply, component_axis]

theorem row_graph (b : X) : row (tiltCovector b) = Pair.covector b := by
  apply ContinuousLinearMap.ext
  intro v
  simp [row_apply, Fintype.sum_option, Pair.component_time, Pair.component_space,
    Pair.covector_apply, tiltCovector, dotProduct, sub_eq_add_neg]

theorem expand (v : V) : ∑ i, Pair.component i v • tiltAxis i = v := by
  apply Prod.ext
  · simp [Fintype.sum_option, Pair.component_time, Pair.component_space, tiltAxis,
      Prod.fst_sum]
  · funext j
    simp [Fintype.sum_option, Pair.component_time, Pair.component_space, tiltAxis,
      Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

#print axioms invertible
#print axioms raise_conormal
#print axioms row_graph
#print axioms expand
end ADM.Slice.Dual
