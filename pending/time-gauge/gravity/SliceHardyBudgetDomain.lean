import SliceHardyEnergyApprox
import SliceHardyRate
import SliceStoneWeak

/-! # Maximal energy domain on the positive-frequency subspace -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Gowdy.Weyl GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

theorem energy_fourier (x : ↥(GroupLaw.domain Hardy.flow)) :
    ⇑(fourier (embed (energy flow x))) =ᵐ[volume]
      fun r : ℝ => (r:ℂ) * fourier (embed x.val) r := by
  simpa only [zero_smul,sub_zero] using fourier_defect x 0

/-- Exact strong generator graph in Fourier space, with no initial
differentiability assumption. -/
theorem spectral_graph (x y : Space) :
    (∃ z : ↥(GroupLaw.domain Hardy.flow), z.val = x ∧ energy flow z = y) ↔
      ⇑(fourier (embed y)) =ᵐ[volume] fun r : ℝ => (r:ℂ) * fourier (embed x) r := by
  constructor
  · rintro ⟨z,rfl,rfl⟩
    exact energy_fourier z
  intro h
  apply group.maximal (orbit_dense flow group.joint group.zero group.add 0)
  intro z
  rw [← embed.inner_map_map (energy flow z) x,← embed.inner_map_map z.val y,
    ← fourier.inner_map_map,← fourier.inner_map_map (embed z.val),L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h,energy_fourier z] with r hy hz
  rw [hy,hz,← smul_eq_mul,← smul_eq_mul (r:ℂ),inner_smul_left,inner_smul_right,Complex.conj_ofReal]

theorem spectral_domain (x : Space) :
    x ∈ GroupLaw.domain Hardy.flow ↔ MemLp (fun r : ℝ => (r:ℂ) * fourier (embed x) r) 2 volume := by
  constructor
  · intro hx
    exact (memLp_congr_ae (energy_fourier ⟨x,hx⟩)).mp (Lp.memLp _)
  intro h
  let f := h.toLp _
  have hf : ⇑f =ᵐ[volume] fun r : ℝ => (r:ℂ) * fourier (embed x) r := h.coeFn_toLp
  have hp : fourier.symm f ∈ positive := by
    rw [mem_iff,LinearIsometryEquiv.apply_symm_apply]
    filter_upwards [hf,(mem_iff (embed x)).mp x.property] with r hr he hneg
    rw [hr,he hneg,mul_zero]
  have he : fourier (embed ⟨_,hp⟩) = f := fourier.apply_symm_apply _
  obtain ⟨y,hy,_⟩ := (spectral_graph x ⟨_,hp⟩).mpr (by rw [he]; exact hf)
  exact hy ▸ y.property

variable {a b : ℝ} {x : Space}

theorem band_domain (hp : Shift.Supported (Icc a b) (fourier (embed x))) :
    x ∈ GroupLaw.domain Hardy.flow := by
  rw [spectral_domain]
  refine (Lp.memLp (fourier (embed x))).of_le_mul (c := max |a| |b|) ?_ ?_
  · exact Complex.continuous_ofReal.aestronglyMeasurable.mul (Lp.memLp _).1
  filter_upwards [hp] with r hr
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases h : r ∈ Icc a b
  · refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) (norm_nonneg _)
    · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans h.1)
    · exact h.2.trans ((le_abs_self _).trans (le_max_right _ _))
  rw [hr h,norm_zero,mul_zero,mul_zero]

theorem InBand.mem_domain {N : ℕ} (h : InBand N x) : x ∈ GroupLaw.domain Hardy.flow :=
  band_domain h

#print axioms energy_fourier
#print axioms spectral_graph
#print axioms spectral_domain
#print axioms band_domain
#print axioms InBand.mem_domain

end ADM.Slice.Hardy
