import ModularTime.NoHellinger

noncomputable section
namespace ModularTime.Depth
open Real
open scoped InnerProductSpace ComplexConjugate

variable {ι H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- The outcomes are the index of the first yes and one terminal
    possibility that the procedure stopped without a yes. -/
def roots (u : ι → H) : (l : List ι) → H → Fin (l.length + 1) → ℝ
  | [], x => fun _ => ‖x‖
  | i::l, x => Fin.cons ‖⟪u i,x⟫_ℂ‖ (roots u l (no (u i) x))

theorem positive (u : ι → H) (l : List ι) (x : H) (j : Fin (l.length+1)) :
    0 ≤ roots u l x j := by
  induction l generalizing x with
  | nil => exact norm_nonneg _
  | cons i l ih =>
    cases j using Fin.cases with
    | zero => simp [roots]
    | succ j => simpa only [roots,Fin.cons_succ] using ih (no (u i) x) j

theorem mass {u : ι → H} (hu : Unit u) (l : List ι) (x : H) :
    ∑ j, (roots u l x j)^2 = ‖x‖^2 := by
  induction l generalizing x with
  | nil => simp [roots]
  | cons i l ih =>
    rw [Fin.sum_univ_succ]
    simp only [roots,Fin.cons_zero,Fin.cons_succ]
    exact (congrArg (fun a => ‖⟪u i,x⟫_ℂ‖^2+a) (ih (no (u i) x))).trans (split (hu i) x)

theorem law (u : ι → H) (v : ι → G) (l : List ι) (x : H) (y : G) :
    (∑ j, (roots v l y j - roots u l x j)^2) = hellinger u v l x y := by
  induction l generalizing x y with
  | nil => simp [roots,hellinger]
  | cons i l ih =>
    rw [Fin.sum_univ_succ,hellinger]
    simp only [roots, Fin.cons_zero, Fin.cons_succ]
    exact congrArg (fun a => (‖⟪v i,y⟫_ℂ‖ - ‖⟪u i,x⟫_ℂ‖)^2+a) (ih (no (u i) x) (no (v i) y))

def pay (K κ c : ℝ) (L : ℕ) :=
  min (2*((2+K)*κ)^2) ((4:ℝ)^L * κ^4 *
    (2*(2+K)^2+(7+9*K+2*K^2)^2+((8+18*K+5*K^2)/c)^2))

theorem pay_pos (K κ c : ℝ) (L : ℕ) : 0 ≤ pay K κ c L := by
  unfold pay
  exact le_min (by positivity) (by positivity)

theorem cost {u : ι → H} {v : ι → G} {J : H →ₗ[ℂ] G} {W : H →ₗᵢ[ℂ] G}
    {K κ c : ℝ} {x : H} {y : G} {L : ℕ}
    (p : Comparison u v J W K κ) (s : Start J W κ x y)
    (l : List ι) (m : l.length ≤ L) (hc : 0 < c)
    (r : c ≤ (2:ℝ)^l.length * ‖path u l x‖) :
    (∑ j, (roots v l y j - roots u l x j)^2) ≤ pay K κ c L := by
  rw [law]
  obtain ⟨a,b⟩ := p.both s l hc r
  exact le_min a (b.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) m)
      (by positivity)) (by positivity)))

end ModularTime.Depth

