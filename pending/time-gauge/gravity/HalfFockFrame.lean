import HalfFockBase

/-! # Elementary orthogonal extension for finite-dimensional projections -/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 190000

theorem B_sub (f h k : R) : B f (h-k) = B f h - B f k := by simp [B,mul_sub]

def Orth (V : Set R) (u : R) := ∀ f ∈ V, B f u = 0
def Projects (V : Set R) := ∀ f : R, ∃ g ∈ V, Orth V (f-g)

def enlarge (V : Set R) (u : R) := {x | ∃ h ∈ V, ∃ t : ℝ, x = h + t • u}

theorem enlarge_subset (V : Set R) (u : R) : V ⊆ enlarge V u := by
  intro h hh
  exact ⟨h,hh,0,by rw [zero_smul,add_zero]⟩

variable {V : Set R} {u : R}

theorem Projects.extend (hv : Projects V) (hu : Orth V u) (he : B u u = 1) :
    Projects (enlarge V u) := by
  intro f
  obtain ⟨g,hg,ho⟩ := hv f
  let a := avg (u * (f-g))
  have ha : B u (f-g) = (a:ℂ) := rfl
  refine ⟨g+a • u,⟨g,hg,a,rfl⟩,?_⟩
  rintro _ ⟨h,hh,t,rfl⟩
  rw [← sub_sub,B_sub,B_smul,B_symm (h+_),B_add,B_smul,B_symm _ h,B_symm (f-g) u,
    ho h hh,ha,B_symm (h+_),B_add,B_smul,B_symm _ h,hu h hh,he]
  ring

theorem Projects.new_axis (hv : Projects V) {f : R} (hf : f ∉ V) :
    ∃ u, Orth V u ∧ B u u = 1 ∧ f ∈ enlarge V u := by
  obtain ⟨g,hg,ho⟩ := hv f
  have hne : f-g ≠ 0 := sub_ne_zero.mpr (by rintro rfl; contradiction)
  have hp := Weight.lapse_square_pos hne
  rw [pow_two] at hp
  let a := Real.sqrt (avg ((f-g)*(f-g)))
  have ha : 0 < a := Real.sqrt_pos.mpr hp
  have he : B (f-g) (f-g) = (a:ℂ)^2 := by
    rw [← Complex.ofReal_pow]
    exact congrArg Complex.ofReal (Real.sq_sqrt hp.le).symm
  refine ⟨a⁻¹ • (f-g),?_,?_,g,hg,a,?_⟩
  · intro y hy
    rw [B_smul,ho y hy,mul_zero]
  · rw [B_smul,B_symm,B_smul,he,Complex.ofReal_inv]
    have h : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    field_simp
  · rw [smul_inv_smul₀ ha.ne',add_sub_cancel]

#print axioms Projects.extend
#print axioms Projects.new_axis
end ADM.Quantum.HalfFock
