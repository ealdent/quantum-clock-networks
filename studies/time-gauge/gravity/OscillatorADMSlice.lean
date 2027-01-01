import OscillatorADMBridge

/-! # A faithful family of Gaussian slices on the represented wave space -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Filter
open scoped Topology InnerProductSpace
open HalfFock (P embed Space)
open HalfFock.Oscillator (generator)
open HalfFock.Oscillator.Profile (Positive Solution)
open HalfFock.Oscillator.Approx
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


variable {m c : ℝ} {v w : Wave} {F G : R → P} {σ : R}

theorem Represents.add (h : Represents m v F) (k : Represents m w G) :
    Represents m (v+w) (fun s => F s + G s) :=
  fun z => congrArg₂ (· + ·) (h z) (k z)

theorem Represents.smul (h : Represents m v F) (a : ℂ) :
    Represents m (a • v) (fun s => a • F s) :=
  fun z => congrArg (a * ·) (h z)

theorem Cylinder.smul (h : Cylinder m v F) (a : ℂ) :
    Cylinder m (a • v) (fun s => a • F s) := by
  obtain ⟨w,e⟩ := cylinder_of_section m (h.section_mem.smul a)
  have q : a • v = w :=
    Subtype.ext (funext fun z => (h.represents.smul a z).trans (e.represents z).symm)
  rwa [q]

namespace WaveGraph

/-- Inputs lie in the jointly polynomial ADM test space. -/
def tests (m : ℝ) : Submodule ℂ Wave where
  carrier := {v | ∃ F, Cylinder m v F}
  zero_mem' := by
    obtain ⟨w,h⟩ := cylinder_of_section m (Section.constant 0)
    have e : w = 0 := Subtype.ext (funext fun z => h.represents z)
    exact ⟨_,e ▸ h⟩
  add_mem' := fun ⟨_,h⟩ ⟨_,k⟩ => ⟨_,h.add k⟩
  smul_mem' := fun a _ ⟨_,h⟩ => ⟨_,h.smul a⟩

/-- The output may depend nonpolynomially on the clock profile. -/
def represented (m : ℝ) : Submodule ℂ Wave where
  carrier := {v | ∃ F, Represents m v F}
  zero_mem' := ⟨fun _ => 0,fun _ => rfl⟩
  add_mem' := fun ⟨_,h⟩ ⟨_,k⟩ => ⟨_,h.add k⟩
  smul_mem' := fun a _ ⟨_,h⟩ => ⟨_,h.smul a⟩

theorem tests_le (m : ℝ) : tests m ≤ represented m := by
  rintro v ⟨F,h⟩
  exact ⟨F,h.represents⟩

def sectionOf (v : tests m) : R → P := (show ∃ F, Cylinder m v.val F from v.property).choose

theorem joint (v : tests m) : Cylinder m v.val (sectionOf v) :=
  (show ∃ F, Cylinder m v.val F from v.property).choose_spec

def lift (m : ℝ) (h : Section F) : tests m :=
  ⟨(cylinder_of_section m h).choose,F,(cylinder_of_section m h).choose_spec⟩

theorem lift_spec (m : ℝ) (h : Section F) : Cylinder m (lift m h).val F :=
  (cylinder_of_section m h).choose_spec

private def read (v : represented m) (σ : R) : Space :=
  embed ((show ∃ F, Represents m v.val F from v.property).choose σ)

private theorem read_eq (hm : 0 < m) (hs : Positive σ)
    (v : represented m) (h : Represents m v.val F) : read v σ = embed (F σ) :=
  (((show ∃ F, Represents m v.val F from v.property).choose_spec).equivalence hm h).mp rfl σ hs

/-- This linear map is independent of every profile presentation. -/
def slice (hm : 0 < m) (hs : Positive σ) : represented m →ₗ[ℂ] Space where
  toFun v := read v σ
  map_add' v w := by
    obtain ⟨F,h⟩ := v.property
    obtain ⟨G,k⟩ := w.property
    rw [read_eq hm hs (v+w) (h.add k),read_eq hm hs v h,read_eq hm hs w k,map_add]
  map_smul' a v := by
    obtain ⟨F,h⟩ := v.property
    rw [read_eq hm hs (a • v) (h.smul a),read_eq hm hs v h,map_smul]
    rfl

theorem slice_eq (hm : 0 < m) (hs : Positive σ)
    (v : represented m) (h : Represents m v.val F) : slice hm hs v = embed (F σ) :=
  read_eq hm hs v h

theorem faithful (hm : 0 < m) (u v : represented m) :
    u = v ↔ ∀ σ, ∀ hs : Positive σ, slice hm hs u = slice hm hs v := by
  obtain ⟨F,h⟩ := u.property
  obtain ⟨G,k⟩ := v.property
  rw [Subtype.ext_iff,h.equivalence hm k]
  simp only [slice_eq hm _ u h,slice_eq hm _ v k]

#print axioms tests_le
#print axioms lift_spec
#print axioms slice_eq
#print axioms faithful
end WaveGraph
end ADM.Quantum.Response
