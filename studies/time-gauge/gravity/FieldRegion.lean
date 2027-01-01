import EulerDensity

/-! Variations on admissible fields with an optional index symmetry.
For a metric the involution transposes the two indices. Both copies of
an off-diagonal component enter the pairing. -/
noncomputable section
namespace Wheeler
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 600000
open TorusSpace Filter
open scoped Topology
variable {J : Type}

def project (s : Equiv.Perm J) : Module.End ℝ (Fields J) where
  toFun v j := (2:ℝ)⁻¹ • (v j + v (s j))
  map_add' a b := by funext j; simp [smul_add]; abel
  map_smul' r a := by funext j; simp only [Pi.smul_apply, RingHom.id_apply, ← smul_add, smul_comm r]

theorem project_local (s : Equiv.Perm J) (a : R) :
    Contact.Local (Contact.fieldMult J a) (Contact.fieldMult J a) (project s) := by
  apply Contact.Local.commutes
  apply LinearMap.ext
  intro v
  funext j
  change (2:ℝ)⁻¹ • (a * v j + a * v (s j)) = a * ((2:ℝ)⁻¹ • (v j + v (s j)))
  rw [← mul_add, mul_smul_comm]

structure Region (J : Type) where
  flip : Equiv.Perm J
  twice : Function.Involutive flip
  carrier : Set (Fields J)
  near : ∀ z ∈ carrier, ∀ v, ∀ᶠ t : ℝ in 𝓝 0, z + t • project flip v ∈ carrier

namespace Region
variable (B : Region J)

abbrev Config := ↥B.carrier

def move (z : B.Config) (v : Fields J) (t : ℝ) : B.Config := by
  classical
  exact if h : z.val + t • project B.flip v ∈ B.carrier then ⟨_,h⟩ else z

@[simp] theorem start (z : B.Config) (v : Fields J) : B.move z v 0 = z := by
  apply Subtype.ext
  unfold move
  split <;> simp

theorem coordinate (z : B.Config) (v : Fields J) (j : J) :
    JetVariation (fun t => (B.move z v t).val j) (project B.flip v j) := by
  apply (JetVariation.line (z.val j) _).congr
  filter_upwards [B.near _ z.property v] with t ht
  rw [move, dif_pos ht]
  rfl

theorem reflected (v : Fields J) (j : J) : project B.flip v (B.flip j) = project B.flip v j := by
  change (2:ℝ)⁻¹ • (v (B.flip j) + v (B.flip (B.flip j))) = _
  rw [B.twice j, add_comm]
  rfl

theorem projected {v : Fields J} (h : ∀ j, v (B.flip j) = v j) : project B.flip v = v := by
  funext j
  change (2:ℝ)⁻¹ • (v j + v (B.flip j)) = _
  rw [h, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
end Region

variable [Fintype J]
def pairing : Fields J →ₗ[ℝ] Fields J →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p v => ∑ j, avg (p j * v j))
    (by intros; simp [add_mul, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum])
    (by intros; simp [mul_add, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum])


theorem pairing_def (p v : Fields J) : pairing p v = ∑ j, avg (p j * v j) := rfl

theorem pairing_separates (p : Fields J) (he : ∀ v, pairing p v = 0) : p = 0 := by
  classical
  funext j
  apply avg_square
  have h := he (Pi.single j (p j))
  rw [pairing_def, Finset.sum_eq_single j] at h
  · simpa using h
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

theorem pairing_project (B : Region J) (p v : Fields J) :
    pairing (project B.flip p) v = pairing p (project B.flip v) := by
  have h : ∑ j, avg (p (B.flip j) * v j) = ∑ j, avg (p j * v (B.flip j)) := by
    rw [← Equiv.sum_comp B.flip (fun j => avg (p j * v (B.flip j)))]
    simp only [B.twice _]
  simp only [pairing_def, project, LinearMap.coe_mk, AddHom.coe_mk, smul_mul_assoc,
    mul_smul_comm, map_smul, smul_eq_mul, add_mul, mul_add, map_add, ← Finset.mul_sum,
    Finset.sum_add_distrib, h]

#print axioms project_local
#print axioms Region.coordinate
#print axioms pairing_separates
#print axioms pairing_project
end Wheeler
