import ModularTime.NoStep

noncomputable section
namespace ModularTime.Depth
open Real
open scoped InnerProductSpace ComplexConjugate

variable {ι H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def path (u : ι → H) : List ι → H → H
  | [], x => x
  | i::l, x => path u l (no (u i) x)

def variation (u : ι → H) : List ι → H → ℝ
  | [], _ => 0
  | i::l, x => ‖⟪u i,x⟫_ℂ‖ + variation u l (no (u i) x)

def Unit (u : ι → H) := ∀ i, ‖u i‖ = 1

variable {u : ι → H}

theorem move (u : ι → H) (l w : List ι) (x : H) :
    path u (l++w) x = path u w (path u l x) := by
  induction l generalizing x <;> simp_all [path]

theorem splitVariation (u : ι → H) (l w : List ι) (x : H) :
    variation u (l++w) x = variation u l x + variation u w (path u l x) := by
  induction l generalizing x <;> simp_all [variation,path,add_assoc]

theorem variationPos (u : ι → H) (l : List ι) (x : H) : 0 ≤ variation u l x := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons i l ih => exact add_nonneg (norm_nonneg _) (ih _)

theorem shorter (h : Unit u) (l : List ι) (x : H) : ‖path u l x‖ ≤ ‖x‖ := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons i l ih => exact (ih _).trans (drop (h i) _)

theorem travel (h : Unit u) (l : List ι) (x : H) : ‖x - path u l x‖ ≤ variation u l x := by
  induction l generalizing x with
  | nil => simp [path,variation]
  | cons i l ih =>
    rw [variation,path,← size_step (h i)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add le_rfl (ih _))

theorem contact (h : Unit u) {i : ι} {l : List ι} (p : i ∈ l) (x : H) :
    ‖⟪u i,x⟫_ℂ‖ ≤ variation u l x := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem p
  rw [splitVariation,variation]
  have z := norm_inner_le_norm (𝕜 := ℂ) (u i) (x-path u l x)
  rw [inner_sub_right,h i,one_mul] at z
  apply le_trans (norm_le_norm_sub_add _ ⟪u i,path u l x⟫_ℂ)
  linarith [travel h l x,variationPos u r (no (u i) (path u l x))]

theorem survives (h : Unit u) (a : ∀ i j, 1/2 ≤ ‖⟪u i,u j⟫_ℂ‖)
    {i : ι} {x : H} (p : ⟪u i,x⟫_ℂ = 0) (l : List ι) :
    (1/2:ℝ)^l.length * ‖x‖ ≤ ‖path u l x‖ := by
  induction l generalizing i x with
  | nil => simp [path]
  | cons j l ih =>
    rw [path,List.length_cons,pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (a i j) (norm_nonneg _)).trans (ratio (h i) (h j) p))
      (by positivity)).trans (ih (zero (h j) _))

end ModularTime.Depth

