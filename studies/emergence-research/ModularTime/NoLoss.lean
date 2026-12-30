import ModularTime.NoFrame

noncomputable section
namespace ModularTime.Depth
open Real
open scoped InnerProductSpace ComplexConjugate

variable {ι H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {u : ι → H} {s : Finset ι}

def loss (u : ι → H) (l : List ι) (x : H) := √(‖x‖^2 - ‖path u l x‖^2)

theorem lossPos (u : ι → H) (l : List ι) (x : H) : 0 ≤ loss u l x := sqrt_nonneg _

theorem lossSq (h : Unit u) (l : List ι) (x : H) :
    loss u l x ^ 2 = ‖x‖^2 - ‖path u l x‖^2 :=
  sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (shorter h l x) 2))

theorem total (h : Unit u) (l r : List ι) (x : H) :
    loss u (l++r) x ^ 2 = loss u l x ^ 2 + loss u r (path u l x) ^ 2 := by
  rw [lossSq h,lossSq h,lossSq h,move];ring

theorem moved (u : ι → H) (l : List ι) (inside : ∀ i ∈ l, i ∈ s) (x : H) :
    x-path u l x ∈ V u s := by
  induction l generalizing x with
  | nil => simp [path]
  | cons i l ih =>
    rw [path,show x-path u l (no (u i) x) =
      ⟪u i,x⟫_ℂ • u i + (no (u i) x - path u l (no (u i) x)) by unfold no; abel]
    exact (V u s).add_mem ((V u s).smul_mem _ (member u (inside i (by simp))))
      (ih (fun j hj => inside j (List.mem_cons_of_mem _ hj)) _)

theorem seen (h : Unit u) (e : s.Nonempty) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ l r : List ι, (∀ i ∈ s, i ∈ l) → (∀ i ∈ r, i ∈ s) →
      ∀ x : H, loss u r x ≤ K * variation u l x := by
  obtain ⟨A,p,t⟩ := frame h e
  refine ⟨A*s.card,by positivity,?_⟩
  intro l r hl hr x
  let M := V u s
  let y : M := M.orthogonalProjection x
  let z : H := x - (y:H)
  have orth : ∀ w ∈ V u s, ⟪w,z⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal (K := M) x)
  have hxy : x = (y:H)+z := by unfold z; abel
  have id : ‖x‖^2 = ‖y‖^2 + ‖z‖^2 := by
    rw [hxy,Submodule.coe_norm]
    linarith [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (orth _ y.property)]
  have P := (V u s).sub_mem y.property (moved u r hr x)
  rw [show (y:H)-(x-path u r x) = path u r x-z by unfold z; abel] at P
  have d := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (orth _ P)
  rw [sub_add_cancel] at d
  refine le_trans (b := ‖y‖) ?_ ?_
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [lossSq h]
    nlinarith only [d,id,sq_nonneg ‖path u r x-z‖]
  · have b : ∀ i ∈ s, ‖⟪u i,(y:H)⟫_ℂ‖ ≤ variation u l x := by
      intro i hi
      have w := contact h (hl i hi) x
      have o := orth _ (member u hi)
      rw [show ⟪u i,x⟫_ℂ = ⟪u i,(y:H)⟫_ℂ by
        conv_lhs => rw [hxy,inner_add_right,o,add_zero]] at w
      exact w
    have B := Finset.sum_le_sum b
    rw [Finset.sum_const,nsmul_eq_mul] at B
    rw [mul_assoc]
    exact (t y).trans (mul_le_mul_of_nonneg_left B p.le)

end ModularTime.Depth

