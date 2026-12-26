import ClockFlow.RelativeMinimal

/-! A space of fixed total charge can store arbitrary data
exactly when it has enough cells. No data labels have to survive. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {T : Matrix J I ℂ} {A B : Obs I} {P Q : Obs J}

abbrev Cells (a : J → ℝ) := {x : J // a x = 0}

def park (m : I ↪ J) : Matrix J I ℂ := Matrix.of fun x i => if x=m i then 1 else 0

omit [Fintype I] in
theorem park_iso (m : I ↪ J) : (park m)ᴴ * park m = 1 := by
  ext i j : 1
  simp [Matrix.mul_apply,park,mul_ite,one_apply,eq_comm,apply_ite star]

omit [Fintype I] [DecidableEq I] in
theorem chosen (m : I ↪ J) (a : J → ℝ) (p : ∀ i, a (m i)=0) :
    energy a * park m=0 := by
  ext x i : 1
  rw [energy,diagonal_mul]
  by_cases b : x=m i <;> simp [park,b,p]

def storeAt (a : J → ℝ) : Cells a ↪ J := ⟨Subtype.val,Subtype.val_injective⟩

omit [Fintype I] [DecidableEq I] in
theorem factored {a : J → ℝ} (k : energy a * T=0) :
    park (storeAt a) * (park (storeAt a))ᴴ * T = T := by
  rw [Matrix.mul_assoc]
  ext x i : 1
  by_cases h : a x=0
  · let y : Cells a := ⟨x,h⟩
    rw [Matrix.mul_apply,sum_eq_single y]
    · simp [park,storeAt,Matrix.mul_apply,y,ite_mul]
    · intro z _ u
      have n : x ≠ storeAt a z := fun b => u (Subtype.ext b.symm)
      simp [park,n]
    simp
  have b := congrArg (fun M : Matrix J I ℂ => M x i) k
  rw [energy] at b
  simp only [diagonal_mul,zero_apply,mul_eq_zero,Complex.ofReal_eq_zero] at b
  rw [b.resolve_left h,Matrix.mul_apply]
  apply sum_eq_zero
  intro z _
  have n : x ≠ storeAt a z := fun u => h (u ▸ z.property)
  simp [park,n]

theorem capacity (a : J → ℝ) :
    (∃ S : Matrix J I ℂ, Sᴴ*S=1 ∧ energy a*S=0) ↔
    Fintype.card I ≤ Fintype.card (Cells a) := by
  constructor
  · rintro ⟨S,h,z⟩
    let B := (park (storeAt a))ᴴ * S
    have b : Bᴴ*B=1 := by
      unfold B
      rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
        ← Matrix.mul_assoc (park _),factored z,h]
    calc
      _ = (Bᴴ*B).rank := by rw [b,Matrix.rank_one]
      _ ≤ Bᴴ.rank := (Matrix.rank_mul_le _ _).trans (min_le_left _ _)
      _ ≤ _ := Matrix.rank_le_card_width _
  intro h
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le h
  let m := p.trans (storeAt a)
  exact ⟨park m,park_iso m,chosen m a (fun i => (p i).property)⟩

end ClockFlow.RelativeCode
