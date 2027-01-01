import TorusSharpConeWeight
import TorusSharpConeRaise

/-! # No nonzero commuting positive core weight can bound a canonical shear. -/
noncomputable section
namespace ADM.Quantum.Sharp.Free.Cone
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral)
open NormalField (Op)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {i : Fin 5} {S : Op D} {K : ℝ}

private theorem high (hc : S * Q i = Q i * S) (hn : S ≠ 0) (n : ℕ) :
    ∃ (x : D) (μ : Occ), Top i (S x) μ ∧ n ≤ num i μ := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ : ∃ x, S x ≠ 0 := by
      by_contra! he
      exact hn (LinearMap.ext he)
    obtain ⟨μ,hμ⟩ := has_top i hx
    exact ⟨x,μ,hμ,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨x,μ,hμ,hx⟩ := ih
    have he : S (Q i x) = Q i (S x) := DFunLike.congr_fun hc x
    exact ⟨Q i x,up i μ,he.symm ▸ hμ.next,by rw [num_up]; omega⟩

/-- Abstract version. A nonzero invariant-core weight cannot dominate the physical
    norm of Sx while growing at most geometrically along every Q-orbit. -/
theorem no_growth (hc : S * Q i = Q i * S) (W : D → ℝ)
    (hn : ∀ x, 2 * ‖j (S x)‖ ^ 2 ≤ W x)
    (hg : ∀ x, W (Q i x) ≤ K^2 * W x) : S = 0 := by
  by_contra he
  have below {x : D} {μ : Occ} (hμ : Top i (S x) μ) :
      2 * ‖S x μ‖ ^ 2 ≤ W x :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (coeff_le (S x) μ) 2) (by norm_num)).trans (hn x)
  have pos {x : D} {μ : Occ} (hμ : Top i (S x) μ) : 0 < W x :=
    (mul_pos (by norm_num) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hμ.live))).trans_le (below hμ)
  obtain ⟨N,hN⟩ := exists_nat_gt (8 * K^2)
  obtain ⟨y,ν,hν,hy⟩ := high hc he N
  let r := ‖S y ν‖ ^ 2 / W y
  have hr : 0 < r := div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hν.live)) (pos hν)
  have grow (n : ℕ) : ∃ (x : D) (μ : Occ), Top i (S x) μ ∧ N ≤ num i μ ∧
      ((n : ℝ) + 1) * r * W x ≤ ‖S x μ‖ ^ 2 := by
    induction n with
    | zero =>
      refine ⟨y,ν,hν,hy,?_⟩
      simp only [Nat.cast_zero,zero_add,one_mul,r,div_mul_cancel₀ _ (pos hν).ne',le_refl]
    | succ n ih =>
      obtain ⟨x,μ,hμ,hx,hg₀⟩ := ih
      have he' : S (Q i x) = Q i (S x) := DFunLike.congr_fun hc x
      refine ⟨Q i x,up i μ,he'.symm ▸ hμ.next,by rw [num_up]; omega,?_⟩
      have he'' : (N : ℝ) ≤ (num i μ : ℝ) := by exact_mod_cast hx
      have hl : 2 * K^2 ≤ ((num i μ : ℝ) + 1)/4 := by linarith
      rw [he',hμ.next_sq,Nat.cast_succ]
      calc
        _ ≤ (2 * ((n:ℝ)+1)) * r * (K^2 * W x) := by
          have hwn : 0 ≤ W (Q i x) := (pos (show Top i (S (Q i x)) (up i μ) from
            he'.symm ▸ hμ.next)).le
          exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hr.le)
            (hg x) hwn (by positivity)
        _ = 2 * K^2 * (((n:ℝ)+1) * r * W x) := by ring
        _ ≤ 2 * K^2 * ‖S x μ‖ ^ 2 := mul_le_mul_of_nonneg_left hg₀ (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hl (sq_nonneg _)
  obtain ⟨n,hn'⟩ := exists_nat_gt (1/r)
  obtain ⟨x,μ,hμ,_,hx⟩ := grow n
  have hx' : 1 < ((n : ℝ) + 1) * r := by linarith [(div_lt_iff₀ hr).mp hn']
  have hx'' := mul_lt_mul_of_pos_right hx' (pos hμ)
  linarith only [hx,hx'',below hμ,pos hμ]

theorem dominated_zero (hs : NormalField.Sym j S) (hp : ∀ x, 0 ≤ quad S x)
    (hc : S * Q i = Q i * S) (hk : 0 < K)
    (hd : ∀ x, |quad (S * Q i) x| ≤ K * quad S x) : S = 0 :=
  no_growth hc (weight S) (weight_le hs hp) (weight_step hc hk hd)

#print axioms no_growth
#print axioms dominated_zero

end ADM.Quantum.Sharp.Free.Cone
