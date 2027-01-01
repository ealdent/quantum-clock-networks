import ModularTime.AreaLocalBand

/-! Gapped overlap problem with arbitrary vectors and spectators.
The infimum only uses admissible normalized state pairs. -/
noncomputable section
namespace ModularTime.Gowdy.LocalClock
open Real Filter Set Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1450000
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {A B : H →ₗ[ℝ] K} {p q s M g c : ℝ} {x y u v : H}

def ray (x : H) := ‖x‖⁻¹ • x

theorem ray_unit (hx : 1 ≤ ‖x‖^2) : ‖ray x‖ = 1 := by
  have hp : 0 < ‖x‖ := by nlinarith [norm_nonneg x]
  rw [ray,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne']

theorem ray_pair (x y : H) :
    ⟪ray x,ray y⟫_ℝ = ⟪x,y⟫_ℝ/(‖x‖*‖y‖) := by
  rw [ray,ray,real_inner_smul_left,real_inner_smul_right,div_eq_mul_inv,mul_inv]
  ring

theorem ray_cost (hx : A x = 0) (he : ‖A u‖^2=M) (a : ℝ) :
    ‖A (ray (perturb x u a))‖^2 = a^2*M/‖perturb x u a‖^2 := by
  rw [ray,map_smul,show A (perturb x u a) = a • A u by
    rw [perturb,map_add,hx,zero_add,map_smul],norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,he,inv_pow]
  ring

def costs (A B : H →ₗ[ℝ] K) (p q r : ℝ) : Set ℝ :=
  {E | ∃ x y, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ r ≤ ⟪x,y⟫_ℝ ∧
              E = mean p q (‖A x‖^2) (‖B y‖^2)}

theorem feasible (F : Band A B M g) (G : Band B A M g) (D : Contact A B c)
    (hp : 0 < p) (hq : 0 < q) (ht : p+q=1) (hs : 0 < s)
    (hm : 0 < M) (hg : 0 < g) (hc : 0 ≤ c) (hr : c+s ≤ 1) (hl : 2*s ≤ M*g) :
    ∃ E ∈ costs A B p q (c+s), ratio p q s M E ≤ factor s M g^2 := by
  obtain ⟨x,y,hx,hy,h₁,h₂,h₀⟩ := D.exact_pair
  obtain ⟨u,hu,h₃,h₄,h₅⟩ := F.direction hg hx hy h₂
  obtain ⟨v,hv,k₃,k₄,k₅⟩ := G.direction hg hy hx h₁
  rw [real_inner_comm] at k₃
  obtain ⟨a,b,ha,hb⟩ := trial_bound hp hq ht hs hm hg hl hc hr h₁ h₂ hu hv h₀ k₃ h₃ h₄ k₄
  refine ⟨_,⟨ray (perturb x u a),ray (perturb y v b),ray_unit (perturb_floor h₁ hu a),
    ray_unit (perturb_floor h₂ hv b),?_,?_⟩,hb⟩
  · rwa [ray_pair]
  · rw [ray_cost hx h₅,ray_cost hy k₅]

theorem sandwich (F : Band A B M g) (G : Band B A M g) (D : Contact A B c)
    (hp : 0 < p) (hq : 0 < q) (ht : p+q=1) (hs : 0 < s)
    (hm : 0 < M) (hg : 0 < g) (hc : 0 ≤ c) (hr : c+s ≤ 1) (hl : 2*s ≤ M*g) :
    ratio p q s M (sInf (costs A B p q (c+s))) ∈
      Icc (1-√(p*q)*s/(g*M)) (factor s M g^2) := by
  obtain ⟨E,hE,he⟩ := feasible F G D hp hq ht hs hm hg hc hr hl
  have h0 : BddBelow (costs A B p q (c+s)) := by
    refine ⟨0,?_⟩
    rintro t ⟨x,y,_,_,_,rfl⟩
    unfold mean
    positivity
  constructor
  · have hi : 1-√(p*q)*s/(g*M) = 1-2*loss p q s M g 0 := by
      rw [loss,zero_div,zero_add]
      field_simp
    rw [hi,ratio,le_div_iff₀ (by positivity),← div_le_iff₀' hm]
    apply le_csInf ⟨E,hE⟩
    rintro t ⟨x,y,hx,hy,hxy,rfl⟩
    rw [div_le_iff₀' hm,← le_div_iff₀ (by positivity)]
    exact band_lower F G D hp hq ht hs hm hg hx hy hxy
  · exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (csInf_le h0 hE) hm.le) (by positivity)).trans he

end ModularTime.Gowdy.LocalClock
