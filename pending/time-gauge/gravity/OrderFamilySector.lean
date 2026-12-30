import OrderFamilyExpansion

/-! # A common domain before evaluating the power parameter -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace Family
def baseDegree (start step : ℤ) (j : ℕ) := start + step * (j:ℤ)

def shift (α : ℂ) : End where
  toFun p j := ((j:ℂ)-α) • p j
  map_add' p q := by funext j; simp only [Pi.add_apply,smul_add]
  map_smul' b p := by funext j; simp only [Pi.smul_apply,RingHom.id_apply]; rw [smul_comm]

theorem shift_at (α : ℂ) (p : E) (j : ℕ) : shift α p j = ((j:ℂ)-α) • p j := rfl

/-- The real offset is the scalar energy shift of the leading datum.
The two concrete choices are zero and minus the frequency. -/
structure Sector (B : Theory) where
  start : ℤ
  step : ℤ
  α : ℂ
  offset : ℝ
  balance : Complex.I * (rateH B.c:ℂ) * ((start:ℂ) + step * α) / 3 = offset
  space : Submodule ℂ E
  index : ∀ v ∈ space, shift α v ∈ space
  scale : ∀ t v, v ∈ space → sweep (baseDegree start step) t v ∈ space
  scalar : ∀ s v, v ∈ space → spin s v ∈ space
  normal : ∀ N, Preserves space (B.op N)
  spatial : ∀ X, Preserves space (D X)
  kinetic : Preserves space scalarK

variable {B : Theory} (S : Sector B)

def Sector.base := baseDegree S.start S.step
def Sector.null : Submodule ℂ E := S.space.map (shift S.α)

theorem null_iff (v : E) : v ∈ S.null ↔ ∃ p ∈ S.space, shift S.α p = v := Iff.rfl

theorem Sector.null_le : S.null ≤ S.space := by
  rintro v ⟨p,k,rfl⟩
  exact S.index p k

theorem Sector.sweep_null (t : ℝ) : ∀ v ∈ S.null, sweep S.base t v ∈ S.null := by
  rintro v ⟨p,k,rfl⟩
  refine ⟨_,S.scale t p k,?_⟩
  funext j
  change shift S.α (sweep S.base t p) j = sweep S.base t (shift S.α p) j
  rw [shift_at,sweep_at,sweep_at,shift_at,map_smul,smul_comm]

theorem Sector.preserves_null {A : Op} (h : Preserves S.space A) : Preserves S.null A := by
  rintro v ⟨p,k,rfl⟩
  refine ⟨_,h k,?_⟩
  funext j
  rw [shift_at,act_at,act_at,shift_at,map_smul]

theorem Sector.eigen_null {p : E} (h : p ∈ S.space) (a : ℂ) :
    (fun j : ℕ => (a*((j:ℂ)-S.α)) • p j) ∈ S.null := by
  have e : a • shift S.α p = (fun j : ℕ => (a*((j:ℂ)-S.α)) • p j) := by
    funext j
    rw [Pi.smul_apply,shift_at,smul_smul]
  rw [←e]
  exact S.null.smul_mem a ⟨p,h,rfl⟩

#print axioms Sector.null_le
#print axioms Sector.sweep_null
#print axioms Sector.preserves_null
#print axioms Sector.eigen_null
end Family
end Order

end ADM.Quantum.Response
