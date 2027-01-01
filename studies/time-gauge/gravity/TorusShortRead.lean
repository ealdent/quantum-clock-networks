import TorusShortDevice

/-! # Converting the two calibrated settings into physical scale estimates -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}

open TorusTomography (Probe Resolves decode)
open Boundary (particles)
open TorusRead (read)
open scoped Classical

variable {A : Family} {κ ν h C : ℝ} {q : ℝ → ↥neutral} {R : Finset AllMode}

def interval (s h ν : ℝ) := Icc s (s+h*halfPeriod ν)

theorem unscale {r : ℝ} (hh : 0 < h) (hr : r ∈ interval s h ν) :
    ∃ y ∈ Icc 0 (halfPeriod ν), r = s+h*y := by
  refine ⟨(r-s)/h,⟨div_nonneg (sub_nonneg.mpr hr.1) hh.le,
    (div_le_iff₀ hh).mpr (by linarith [hr.2])⟩,?_⟩
  rw [mul_div_cancel₀ _ hh.ne',add_sub_cancel]

theorem in_interval (hh : 0 < h) (hn : ν ≠ 0) : s ∈ interval s h ν :=
  ⟨le_rfl,le_add_of_nonneg_right (mul_pos hh (duration_pos hn)).le⟩

def Scope (R : Finset AllMode) (h C : ℝ) (q : ℝ → ↥neutral)
    (P : Finset (Probe particles)) : Prop :=
  P.card ≤ 2 ∧ ∀ w ∈ P, w.x = plus ground q h ∧
    (w.p = plus ground q h ∨ w.p = quad ground q h) ∧ Uses R h C w.p ∧ Uses R h C w.x

theorem readings (hc : Calibrated A κ s ν q) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ {R : Finset AllMode} {C : ℝ}, 0 ≤ C → Uses R h C (q h) →
      ∃ P, Scope R h C q P ∧
        Resolves (A h) (κ/h) s (interval s h ν) P (sensitivity ν/h) := by
  filter_upwards [self_mem_nhdsWithin,hc.full] with h hh hs R C hC hq
  change 0 < h at hh
  obtain ⟨hu,hv⟩ := hc.unit _ hh
  obtain ⟨hx,hy⟩ := devices hC hq
  let X : Probe particles := ⟨_,_,hx.1,hx.1,hu,hu⟩
  let Y : Probe particles := ⟨_,_,hy.1,hx.1,hv,hu⟩
  refine ⟨{X,Y},⟨?_,?_⟩,?_⟩
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact ⟨rfl,Or.inl rfl,hx,hx⟩
    · exact ⟨rfl,Or.inr rfl,hy,hx⟩
  intro r hr t ht
  obtain ⟨v,hv',rfl⟩ := unscale hh hr
  obtain ⟨w,hw',rfl⟩ := unscale hh ht
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hh,← mul_assoc,div_mul_cancel₀ _ hh.ne']
  rcases le_max_iff.mp (hs _ hv' _ hw') with he|he
  · exact ⟨X,by simp,he⟩
  · exact ⟨Y,by simp,he⟩

#print axioms unscale
#print axioms readings

end ADM.Quantum.TorusAtlas.Clip.Short
