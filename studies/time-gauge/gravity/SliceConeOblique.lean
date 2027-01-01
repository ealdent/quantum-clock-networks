import SliceConeObliqueGram

/-! # Signed slant laws on a common patch, allowing mixed time orientations -/
noncomputable section
namespace ADM.Slice.Cone
open Filter
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {z : Jet} {e : V} {π : V →L[ℝ] X} {α : V →L[ℝ] ℝ}
  {f g : Frame} {l : Cov} {t : ℝ}

/-- A transverse vector detects the nonvanishing of the tilted conormal
on any adapted unit normal. -/
theorem slant_ne (ha : Adapted z e π α) (ht : slant z e l t ∈ f.dom) :
    speedAt f z e π α l t ≠ 0 := by
  intro h
  have hv := congrArg (α - t • l.comp π) (f.split_formula ht e)
  rw [map_add, map_smul, ha.conormal, add_zero] at hv
  change (α - t • l.comp π) e = _ • speedAt f z e π α l t at hv
  rw [h, smul_zero] at hv
  simp [ha.one, ha.proj_e] at hv

theorem slant_ratio (ha : Adapted z e π α) (ht : slant z e l t ∈ f.dom)
    (g : Frame) :
    Sample.Binary.ratio f g (slant z e l t) =
      speedAt g z e π α l t / speedAt f z e π α l t := by
  apply (eq_div_iff (slant_ne ha ht)).mpr
  have h := congrArg (α - t • l.comp π) (f.split_formula ht (g.n (slant z e l t)))
  rw [map_add, map_smul, ha.conormal, add_zero, smul_eq_mul,
    f.sym _ ht (g.n _) (f.n _)] at h
  exact h.symm

theorem speedAt_continuous (hz : z ∈ f.dom) (e : V) (π : V →L[ℝ] X)
    (α : V →L[ℝ] ℝ) (l : Cov) :
    ContinuousAt (speedAt f z e π α l) 0 := by
  have h0 : slant z e l 0 ∈ f.dom := by rwa [slant_zero]
  have hc : ContinuousAt (fun t => f.n (slant z e l t)) 0 :=
    (f.smoothAt h0).continuousAt.comp (slant_continuous z e l).continuousAt
  exact (α.continuous.continuousAt.comp hc).sub
    (continuousAt_id.mul ((l.comp π).continuous.continuousAt.comp hc))

/-- Each normal keeps its own sign, which can differ from frame to frame. -/
theorem slant_orientation (ha : Adapted z e π α) (hz : z ∈ f.dom) (l : Cov) :
    ∀ᶠ t : ℝ in 𝓝 0, slant z e l t ∈ f.dom ∧
      0 < speedAt f z e π α l t * α (f.n z) := by
  have h0 : slant z e l 0 ∈ f.dom := by rwa [slant_zero]
  have hp : 0 < speedAt f z e π α l 0 * α (f.n z) := by
    have hs := sq_pos_of_ne_zero (slant_ne ha h0)
    simpa only [speedAt_zero, sq] using hs
  exact ((slant_continuous z e l).continuousAt.eventually (f.isOpen.eventually_mem h0)).and
    (((speedAt_continuous hz e π α l).mul continuousAt_const).eventually (Ioi_mem_nhds hp))

/-- The law with no choice of a common sign, initial shift, or special
immersion. The finite index set permits a single neighborhood for all
the individual orientation and admissibility conditions. -/
theorem slant_signed {ι : Type*} [Fintype ι] (F : ι → Frame) {z : Jet} {e : V}
    {π : V →L[ℝ] X} {α : V →L[ℝ] ℝ}
    (ha : Adapted z e π α) (l : Cov) (hz : z ∈ Multi.common F) :
    let r i := α ((F i).n z)
    let u i := l (π ((F i).n z))
    let m i := l ((F i).up z l)
    let b i := speedAt (F i) z e π α l
    ∀ᶠ t in 𝓝 (0:ℝ), slant z e l t ∈ Multi.common F ∧
      (∀ i, 0 < b i t * r i) ∧
      (∀ i j, Sample.Binary.ratio (F j) (F i) (slant z e l t) = b i t / b j t) ∧
      (∀ i, (b i t)^2 = (r i - t*u i)^2 - t^2*m i) ∧
      ∀ i, (b i t)^2 * l ((F i).up (slant z e l t) l) = m i * (r i)^2 := by
  dsimp only
  have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, slant z e l t ∈ (F i).dom ∧
      0 < speedAt (F i) z e π α l t * α ((F i).n z) :=
    eventually_all.mpr fun i => slant_orientation ha (hz i) l
  filter_upwards [hall] with t ht
  exact ⟨fun i => (ht i).1, fun i => (ht i).2, fun i j => slant_ratio ha (ht j).1 (F i),
    fun i => slant_square ha (hz i) (ht i).1, fun i => slant_raise ha (hz i) (ht i).1⟩

/-- Specialization to a common positive orientation. -/
theorem slant_law {ι : Type*} [Fintype ι] (F : ι → Frame) {z : Jet} {e : V}
    {π : V →L[ℝ] X} {α : V →L[ℝ] ℝ}
    (ha : Adapted z e π α) (l : Cov) (hz : z ∈ Multi.common F)
    (hr : ∀ i, 0 < α ((F i).n z)) :
    let r i := α ((F i).n z)
    let u i := l (π ((F i).n z))
    let m i := l ((F i).up z l)
    let b i := speedAt (F i) z e π α l
    ∀ᶠ t in 𝓝 (0:ℝ), slant z e l t ∈ Multi.common F ∧
      (∀ i, 0 < b i t) ∧
      (∀ i j, Sample.Binary.ratio (F j) (F i) (slant z e l t) = b i t / b j t) ∧
      (∀ i, (b i t)^2 = (r i - t*u i)^2 - t^2*m i) ∧
      ∀ i, (b i t)^2 * l ((F i).up (slant z e l t) l) = m i * (r i)^2 := by
  dsimp only
  filter_upwards [slant_signed F ha l hz] with t ht
  exact ⟨ht.1, fun i => pos_of_mul_pos_left (ht.2.1 i) (hr i).le, ht.2.2⟩

#print axioms slant_ne
#print axioms slant_ratio
#print axioms slant_orientation
#print axioms slant_signed
#print axioms slant_law
end ADM.Slice.Cone
