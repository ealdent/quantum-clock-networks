import ModularTime.AreaDraws

/-! The actual finite schedule. Each slot chooses a label or a null outcome.
Repeated labels within a preparation return the same entry of the panel. -/
noncomputable section
namespace ModularTime.Gowdy.Design
open Real Finset Draws
set_option maxHeartbeats 900000

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω] {m b : ℕ}
variable {n v : ι → ℝ}

abbrev Slots (m b : ℕ) := Fin m × Fin b
abbrev Schedule (m b : ℕ) (ι : Type*) := Slots m b → Option ι
abbrev Panel (m : ℕ) (ι : Type*) := Fin m × ι → ℝ

def pick (n : ι → ℝ) (τ : ℝ) : Option ι → ℝ
  | none => 1-∑ i, n i/τ
  | some i => n i/τ

def draw (v : ι → ℝ) (y : Panel m ι) (j : Slots m b) : Option ι → ℝ
  | none => 0
  | some i => v i*y (j.1,i)

def prob (n : ι → ℝ) (σ : Schedule m b ι) :=
  law (pick n ((m:ℝ)*b)) σ

def score (v : ι → ℝ) (y : Panel m ι) (σ : Schedule m b ι) :=
  total (draw v y) σ

def full (w : ι → ℝ) (y : Panel m ι) :=
  ∑ j : Fin m × ι, (w j.2/m)*y j

theorem pick_one (n : ι → ℝ) (τ : ℝ) : ∑ i, pick n τ i = 1 := by
  rw [Fintype.sum_option];simp [pick]

theorem prob_one (m b : ℕ) (n : ι → ℝ) : ∑ σ : Schedule m b ι, prob n σ = 1 :=
  normalized _ (pick_one _ _)

theorem prob_nonneg (hm : 0 < (m:ℝ)) (hb : 0 < (b:ℝ))
    (hn : n ∈ feasible m ((m:ℝ)*b)) (σ : Schedule m b ι) : 0 ≤ prob n σ := by
  apply prod_nonneg
  intro j _
  cases σ j with
  | none =>
    change 0 ≤ 1-∑ i, n i/((m:ℝ)*b)
    rw [← sum_div]
    exact sub_nonneg.mpr ((div_le_one (mul_pos hm hb)).mpr hn.2)
  | some i => exact div_nonneg (hn.1.1 i) (mul_pos hm hb).le

theorem average_slot (hm : 0 < (m:ℝ)) (hb : 0 < (b:ℝ)) (n v : ι → ℝ) (y : Panel m ι) :
    (∑ j : Slots m b, mean (pick n ((m:ℝ)*b)) (draw v y j)) =
      full (fun i => n i*v i) y := by
  rw [Fintype.sum_prod_type,full,Fintype.sum_prod_type]
  apply sum_congr rfl;intro j _
  simp only [mean,Fintype.sum_option,pick,draw,mul_zero,zero_add,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_sum]
  apply sum_congr rfl;intro i _
  field_simp

theorem variance_slot (hm : 0 < (m:ℝ)) (hb : 0 < (b:ℝ))
    (hn : n ∈ feasible m ((m:ℝ)*b)) (v : ι → ℝ) (y : Panel m ι)
    (hy : ∀ j, y j = 0 ∨ y j = 1) :
    (∑ j : Slots m b, mean (pick n ((m:ℝ)*b)) (fun i => (draw v y j i)^2)) ≤
    ∑ i, n i*(v i)^2 := by
  have hbound (j : Slots m b) :
      mean (pick n ((m:ℝ)*b)) (fun i => (draw v y j i)^2) ≤
      (∑ i, n i*(v i)^2)/((m:ℝ)*b) := by
    simp only [mean,Fintype.sum_option,pick,draw,zero_pow (by decide : 2≠0),mul_zero,zero_add]
    rw [le_div_iff₀ (mul_pos hm hb),mul_comm]
    exact (slot_moments n v (fun i => y (j.1,i)) _ (mul_pos hm hb)
      (fun i => hn.1.1 i) (fun i => hy _)).2
  refine (sum_le_sum (fun j _ => hbound j)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,mul_div_cancel₀ _ (mul_pos hm hb).ne']

theorem conditional (hm : 0 < (m:ℝ)) (hb : 0 < (b:ℝ))
    (hn : n ∈ feasible m ((m:ℝ)*b)) (v : ι → ℝ) (y : Panel m ι)
    (hy : ∀ j, y j = 0 ∨ y j = 1) (μ : ℝ) :
    (∑ σ : Schedule m b ι, prob n σ*(score v y σ-μ)^2) ≤
      (full (fun i => n i*v i) y - μ)^2 + ∑ i, n i*(v i)^2 := by
  have h := centered (pick_one n ((m:ℝ)*b)) (draw v y (b:=b)) μ
  rw [average_slot hm hb] at h
  exact h.trans (add_le_add_left (variance_slot hm hb hn v y hy) _)

theorem sampled (hm : 0 < (m:ℝ)) (hb : 0 < (b:ℝ))
    (hn : n ∈ feasible m ((m:ℝ)*b)) (v : ι → ℝ) (y : Ω → Panel m ι)
    (hy : ∀ ω j, y ω j = 0 ∨ y ω j = 1) (μ : ℝ) (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    (∑ j : Ω × Schedule m b ι, p j.1*prob n j.2*(score v (y j.1) j.2-μ)^2) ≤
      (∑ ω, p ω*(full (fun i => n i*v i) (y ω) - μ)^2) + ∑ i, n i*(v i)^2 := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ ω, p ω*((full (fun i => n i*v i) (y ω)-μ)^2 + ∑ i, n i*(v i)^2) := by
      apply sum_le_sum;intro ω _
      simp only [mul_assoc,← mul_sum]
      exact mul_le_mul_of_nonneg_left (conditional hm hb hn v _ (hy ω) μ) (hp ω)
    _ = _ := by
      simp_rw [mul_add,sum_add_distrib]
      rw [← sum_mul,hp1,one_mul]

end ModularTime.Gowdy.Design
