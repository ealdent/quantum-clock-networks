import YamabeVolume
import OscillatorProfile

/-! The oscillator's exact discrete ambiguity is removed by one *coarse*
geometric reading. No spatial point needs to be designated. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open ShapeTime (sigma sigma_pos run)

variable {m r : ℝ} {z y : Q}

/-- The same four binary probabilities for every smooth half-density probe.
The reference is fixed for this comparison. -/
def Same (m r : ℝ) (z y : Q) :=
  HalfFock.Oscillator.Profile.Readout.Same m r (reference z) (sigma z) (sigma y)

theorem same_iff (hm : m ≠ 0) (hr : r ≠ 0) : Same m r z y ↔
    ∃ n : ℤ, sigma y = Real.exp ((n:ℝ) * (2*Real.pi) * r / m) • sigma z :=
  HalfFock.Oscillator.Profile.Readout.ambiguity hm hr (reference_pos z) (sigma_pos z) (sigma_pos y)

theorem time_alias (hm : m ≠ 0) (hr : r ≠ 0) (h : Same m r z y) :
    ∃ n : ℤ, volumeTime r y - volumeTime r z = (n:ℝ) * (2*Real.pi / m) ∧
      sigma y = Real.exp ((n:ℝ) * (2*Real.pi) * r / m) • sigma z := by
  obtain ⟨n,hn⟩ := (same_iff hm hr).mp h
  refine ⟨n,?_,hn⟩
  rw [volumeTime_scale hr hn]
  field_simp
  ring

theorem coarse_resolves (hm : m ≠ 0) (hr : r ≠ 0)
    (h : Same m r z y) (he : |volumeTime r y - volumeTime r z| < 2*Real.pi / |m|) :
    sigma y = sigma z := by
  obtain ⟨n,ht,hs⟩ := time_alias hm hr h
  have hn : n = 0 := by
    by_contra hne
    have hi : (1:ℤ) ≤ |n| := Int.add_one_le_of_lt (abs_pos.mpr hne)
    have hb : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast hi
    rw [ht,abs_mul,abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi)] at he
    exact (not_lt.mpr (le_mul_of_one_le_left (by positivity) hb)) he
  simpa only [hn,Int.cast_zero,zero_mul,zero_div,Real.exp_zero,one_smul] using hs

theorem geometric_decode (hm : m ≠ 0) (hr : r ≠ 0) (hz : Admits z) (hc : Related z y)
    (he : |volumeTime r y - volumeTime r z| < 2*Real.pi / |m|) :
    Same m r z y ↔ (g y).q = (g z).q := by
  constructor
  · intro h
    exact unique_metric hr hz hc (by
      rw [clock,clock,hc.reference_fixed hz,coarse_resolves hm hr h he])
  intro hq
  have hs : sigma y = sigma z := sigma_eq (by rw [ShapeTime.g_ext hq])
  exact (same_iff hm hr).mpr ⟨0,by
    rw [Int.cast_zero,zero_mul,zero_mul,zero_div,Real.exp_zero,one_smul,hs]⟩

theorem alias_sharp (hm : m ≠ 0) (hr : r ≠ 0) (z : Q) :
    ∃ y : Q, Related z y ∧ Same m r z y ∧
      |volumeTime r y - volumeTime r z| = 2*Real.pi / |m| ∧ (g y).q ≠ (g z).q := by
  let s := 2*Real.pi / m
  let y := run r z (s • (1:R))
  have ht : volumeTime r y - volumeTime r z = s := by
    rw [show volumeTime r y = _ from uniform_time hr z s,add_sub_cancel_left]
  refine ⟨y,related_scale (ShapeTime.exp_pos ((4*r/3) • (s • (1:R)))) rfl,?_,?_,?_⟩
  · apply (same_iff hm hr).mpr
    refine ⟨1,?_⟩
    rw [Int.cast_one,one_mul,show 2*Real.pi*r/m = r*s by unfold s; ring]
    exact uniform_sigma r z s
  · rw [ht,abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  · intro hq
    have hn : s ≠ 0 := div_ne_zero (by positivity) hm
    unfold volumeTime volume at ht
    rw [ShapeTime.g_ext hq,sub_self] at ht
    exact hn ht.symm

#print axioms time_alias
#print axioms coarse_resolves
#print axioms geometric_decode
#print axioms alias_sharp
end ADM.Quantum.Yamabe
