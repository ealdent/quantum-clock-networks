import GowdyRadialEvent
import GowdyTailLaw

/-! # A one-bit obstruction in the invariant algebra

After a fixed rescaling of both position coordinates, consider the bit
k(q_c²+q_s²)>1 at each k. Agreement of the corresponding probabilities
up to errors vanishing in the UV forces equality of the scale labels,
even when arbitrary unit vectors in the physical space are allowed.
-/
noncomputable section
namespace ADM.Gowdy.Physical
open MeasureTheory Filter Position₂ UV UV.Stat
open Weyl (Time)
open scoped Topology NNReal
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 205000

theorem reference_rate (a : ℝ) (ha : 0 ≤ a) :
    (born Weyl.vacuum₂).real (exterior a) = Real.exp (-a) := by
  let v : ℝ≥0 := ⟨1/(2*1),by norm_num⟩
  have hv : 0 < v := by change (0:ℝ) < 1/(2*1); norm_num
  have he : Position.born Weyl.vacuum = ProbabilityTheory.gaussianReal 0 v :=
    Fock.born_gaussian zero_lt_one 0
  rw [Weyl.vacuum₂,born_ket₂,he,rayleigh hv ha]
  norm_num [v]

theorem tail_rate (a : ℝ) (ha : 0 ≤ a) (x : fixed) :
    Tendsto (fun i => ‖threshold i a x‖^2) atTop (𝓝 (‖x‖^2 * Real.exp (-a))) := by
  have h := baseline _ (exterior_measurable a) x.val
  rw [reference_rate a ha] at h
  exact h

def rawBit (t : Time) (i : ℕ) := radial (rawUnits t) (panel_measurable i 1)

theorem rawBit_eq (t : Time) (i : ℕ) : rawBit t i = threshold i t := by
  rw [rawBit,raw_cut,one_mul]

theorem rawBit_rate (t : Time) (x : fixed) (hx : ‖x‖ = 1) :
    Tendsto (fun i => ‖rawBit t i x‖^2) atTop (𝓝 (Real.exp (-t.val))) := by
  simpa only [rawBit_eq,hx,one_pow,one_mul] using tail_rate t t.property.le x

theorem rate_gap (s t : Time) (x y : fixed) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Tendsto (fun i => ‖rawBit s i x‖^2 - ‖rawBit t i y‖^2) atTop
      (𝓝 (Real.exp (-s.val) - Real.exp (-t.val))) :=
  (rawBit_rate s x hx).sub (rawBit_rate t y hy)

theorem rate_rigid (s t : Time) (x y : fixed) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : Tendsto (fun i => ‖rawBit s i x‖^2 - ‖rawBit t i y‖^2) atTop (𝓝 0)) :
    s = t := by
  have h := tendsto_nhds_unique (rate_gap s t x y hx hy) he
  exact Subtype.ext (neg_injective (Real.exp_injective (sub_eq_zero.mp h)))

def before (r t : Time) (i : ℕ) (x : fixed) := ‖rawBit t i (evolve r t x)‖^2

/-- Even agreement on a single unit vector and an unbounded subsequence
of these invariant bits forces the two endpoint areas to coincide. -/
theorem subsequence (r s t : Time) (x y : fixed) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    (he : Tendsto (fun i => before r s (j i) x - before r t (j i) y) atTop (𝓝 0)) :
    s = t := by
  have h := tendsto_nhds_unique
    ((rate_gap s t (evolve r s x) (evolve r t y)
      (((evolve r s).norm_map x).trans hx) (((evolve r t).norm_map y).trans hy)).comp hj) he
  exact Subtype.ext (neg_injective (Real.exp_injective (sub_eq_zero.mp h)))

theorem invariant_iff (r s t : Time) :
    (∃ A : Product.Op fixed, ∀ x i, before r s i (A x) = before r t i x) ↔ s = t := by
  constructor
  · rintro ⟨A,hA⟩
    exact subsequence r s t (A vacuum) vacuum ((A.norm_map vacuum).trans vacuum_unit)
      vacuum_unit (j := id) tendsto_id (by simp [hA])
  · rintro rfl
    exact ⟨LinearIsometryEquiv.refl ℂ fixed,fun _ _ => rfl⟩

#print axioms reference_rate
#print axioms tail_rate
#print axioms rawBit_rate
#print axioms rate_gap
#print axioms rate_rigid
#print axioms subsequence
#print axioms invariant_iff
end ADM.Gowdy.Physical
