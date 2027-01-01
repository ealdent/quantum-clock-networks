import InverseNullOrder

/-!
# The inverse-volume expectation tests the entire negative-weight ideal

No constraint equation or symmetry is required. All statements concern
an arbitrary algebra containing the negative labels and any amplitude
positive on the pointwise order of actual configurations.
-/
noncomputable section
namespace ADM.Quantum.InverseNull
open TorusSpace Wheeler HJ Weight Weight.OrderTest
open Half (Low Pure)
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1100000

variable {G : L → Prop} {ℓ : domain G →ₗ[ℂ] ℂ}
  (ho : OrderPositive ℓ) (hG : ∀ {b : L}, Low b → G b)
  (hw : ℓ (label (hG inverse_low)) = 0) {a : L}

theorem insert_eq (ha : G a) (p : domain G) :
    Weight.insert ha p = times (label ha) p := by
  apply OrderTest.ext
  intro z
  rw [insert_val,mult_apply,times_val,label_val]

/-- Finite linear combinations of arbitrary tests times a single low label. -/
def ideal : Submodule ℂ (domain G) :=
  Submodule.span ℂ {q | ∃ (a : L) (ha : Low a) (p : domain G), q = Weight.insert (hG ha) p}

theorem insert_mem (ha : Low a) (p : domain G) : Weight.insert (hG ha) p ∈ ideal hG :=
  Submodule.subset_span ⟨_,ha,p,rfl⟩

theorem times_mem {p : domain G} (hp : p ∈ ideal hG) (q : domain G) : times p q ∈ ideal hG := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨a,ha,x,rfl⟩ := hp
    have he : times (Weight.insert (hG ha) x) q = Weight.insert (hG ha) (times x q) := by
      apply OrderTest.ext
      intro z
      rw [times_val,insert_val,mult_apply,insert_val,mult_apply,times_val,mul_assoc]
    rw [he]
    exact insert_mem hG ha _
  | zero =>
    have he : times 0 q = 0 := by
      apply OrderTest.ext
      intro z
      rw [times_val]
      exact zero_mul _
    rw [he]
    exact (ideal hG).zero_mem
  | add x y _ _ hx hy =>
    have he : times (x+y) q = times x q + times y q := by
      apply OrderTest.ext
      intro z
      simp only [times_val,Submodule.coe_add,Pi.add_apply,add_mul]
    rw [he]
    exact (ideal hG).add_mem hx hy
  | smul c x _ hx =>
    have he : times (c • x) q = c • times x q := by
      apply OrderTest.ext
      intro z
      simp only [times_val,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mul_assoc]
    rw [he]
    exact (ideal hG).smul_mem c hx

section
include ho hw

theorem times_zero (ha : Low a) (p : domain G) : ℓ (times (label (hG ha)) p) = 0 := by
  have e := ho.squares.radical (low_null ho hG hw ha) p
  rwa [adj_label] at e

theorem insert_zero (ha : Low a) (p : domain G) : ℓ (Weight.insert (hG ha) p) = 0 := by
  rw [insert_eq,times_zero ho hG hw ha]

theorem ideal_le : ideal hG ≤ LinearMap.ker ℓ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,p,rfl⟩
  exact insert_zero ho hG hw ha p

theorem ideal_null {p : domain G} (hp : p ∈ ideal hG) : ℓ (square p) = 0 := by
  have he : square p = times p (adj p) := by
    apply OrderTest.ext
    intro z
    rw [square,times_val,times_val,mul_comm]
  rw [he]
  exact ideal_le ho hG hw (times_mem hG hp _)

theorem insert_null (ha : Low a) (p : domain G) :
    ℓ (square (Weight.insert (hG ha) p)) = 0 :=
  ideal_null ho hG hw (insert_mem hG ha p)

theorem times_null (ha : Low a) (p : domain G) :
    ℓ (square (times (label (hG ha)) p)) = 0 := by
  rw [← insert_eq]
  exact insert_null ho hG hw ha p

theorem realized_zero {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {j : domain G →ₗ[ℂ] K} (h : Realizes ℓ j) (ha : Low a) (p : domain G) :
    j (Weight.insert (hG ha) p) = 0 := h.null (insert_null ho hG hw ha p)

end

include ho in
theorem ideal_iff : ideal hG ≤ LinearMap.ker ℓ ↔ ℓ (label (hG inverse_low)) = 0 := by
  refine ⟨fun h => ?_,ideal_le ho hG⟩
  have e : Weight.insert (hG inverse_low) (start _) = label (hG inverse_low) :=
    insert_start _
  rw [← e]
  exact h (insert_mem hG inverse_low _)

#print axioms times_zero
#print axioms insert_zero
#print axioms ideal_iff
#print axioms ideal_null
#print axioms insert_null
#print axioms realized_zero
end ADM.Quantum.InverseNull
