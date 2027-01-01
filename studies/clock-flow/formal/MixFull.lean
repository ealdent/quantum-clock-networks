import ClockFlow.MixProbability

/-! Existence of one full-support unitary proves necessity of
one reading class for arbitrary control. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {C : Kit I} {U V : Local I} {v : I → ℂ} {i j : I} {z : ℂ}

def flat (I : Type*) : Local I := Matrix.of fun _ _ => 1
def spread (I : Type*) [DecidableEq I] [Fintype I] : Local I :=
  1 + ((Complex.I-1)/(Fintype.card I : ℂ)) • flat I

theorem flat_mul (I : Type*) [Fintype I] :
    flat I * flat I = (Fintype.card I:ℂ) • flat I := by
  ext i j : 1
  simp [flat,Matrix.mul_apply]

theorem full_gate [Nonempty I] : Reversible (spread I) := by
  have b : (Fintype.card I:ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=I)).ne'
  let c := (Complex.I-1)/(Fintype.card I:ℂ)
  have z : c + conj c + conj c * c * Fintype.card I = 0 := by
    simp only [c,map_div₀,map_sub,Complex.conj_I,map_one,map_natCast]
    field_simp
    ring_nf
    simp [Complex.I_sq]
  have e : (flat I)ᴴ=flat I := by ext i j : 1; simp [flat]
  have v : (spread I)ᴴ * spread I = 1 := by
    change ((1:Local I) + c • flat I)ᴴ * (1 + c • flat I) = 1
    rw [conjTranspose_add,conjTranspose_one,conjTranspose_smul,e,← starRingEnd_apply,
      Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,Matrix.smul_mul,
      Matrix.mul_smul,flat_mul]
    calc
      _ = 1 + (c + conj c + conj c*c*Fintype.card I) • flat I := by module
      _ = _ := by rw [z,zero_smul,add_zero]
  exact ⟨v,Matrix.mul_eq_one_comm.mp v⟩

theorem every_entry (i j : I) : spread I i j ≠ 0 := by
  letI : Nonempty I := ⟨i⟩
  have b : (Fintype.card I:ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=I)).ne'
  intro k
  simp only [spread,add_apply,smul_apply,smul_eq_mul,flat,of_apply,mul_one] at k
  have d : (1 : Local I) i j * (Fintype.card I:ℂ) + (Complex.I-1) = 0 := by
    rw [← div_mul_cancel₀ (Complex.I-1) b,← add_mul,k,zero_mul]
  have h := congrArg Complex.im d
  by_cases e : i=j <;> simp [one_apply,e] at h

theorem universal :
    (∀ U, Reversible U → Made C U) ↔ ∀ i j, link C i j := by
  constructor
  · intro h i j
    letI : Nonempty I := ⟨i⟩
    exact (h _ full_gate).travels (.refl i) (every_entry i i) (every_entry j i)
  exact fun h _ a => produce a (fun i j _ => h i j)

end ClockFlow.Mixing
