import ModularTime.AreaLocalMatch

/-! Actual pairs of unit vectors in a common form domain. The two
energy maps can be unbounded for the state norm. Ground spaces may
have arbitrary multiplicity, including spectator factors. -/
noncomputable section
namespace ModularTime.Gowdy.LocalClock
open Real
open scoped InnerProductSpace
set_option maxHeartbeats 1350000
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {A B : H →ₗ[ℝ] K} {p q s M g c : ℝ} {x y z u v : H}

/-- Orthogonal to the full kernel of the energy map. -/
def excited (A : H →ₗ[ℝ] K) (u : H) :=
  ∀ x, A x = 0 → ⟪x,u⟫_ℝ = 0

/-- The first hypothesis supplies the vacuum projection. The last is
a weak inverse equation for every vacuum of the other map. -/
structure Band (A B : H →ₗ[ℝ] K) (M g : ℝ) : Prop where
  project : ∀ z, ∃ x, A x = 0 ∧ excited A (z-x)
  gap : ∀ z, excited A z → g*‖z‖^2 ≤ ‖A z‖^2
  inverse : ∀ y, B y = 0 → ∃ u, excited A u ∧ ‖A u‖^2 = M*‖y‖^2 ∧
    ∀ z, excited A z → ⟪z,y⟫_ℝ = ⟪A z,A u⟫_ℝ

theorem decomposition (hz : ‖z‖ = 1) (hx : A x = 0) (hu : excited A (z-x)) :
    ‖x‖ ≤ 1 := by
  have he := hu x hx
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at he
  have hl := real_inner_le_norm x z
  rw [hz] at hl
  nlinarith

theorem Band.projected (F : Band A B M g) (hz : ‖z‖ = 1) :
    ∃ x, A x = 0 ∧ excited A (z-x) ∧ ‖x‖ ≤ 1 ∧ g*‖z-x‖^2 ≤ ‖A z‖^2 := by
  obtain ⟨x,hx,hu⟩ := F.project z
  refine ⟨x,hx,hu,decomposition hz hx hu,?_⟩
  simpa only [map_sub,hx,sub_zero] using F.gap _ hu

theorem Band.cross (F : Band A B M g) (hm : 0 ≤ M) (hy : B y = 0)
    (hn : ‖y‖ ≤ 1) (hx : A x = 0) (hu : excited A (z-x)) :
    ⟪z-x,y⟫_ℝ ≤ √M * √(‖A z‖^2) := by
  obtain ⟨u,_,he,h⟩ := F.inverse y hy
  have hs : ‖A u‖^2 ≤ M := he.trans_le (mul_le_of_le_one_right hm
    (by simpa using pow_le_pow_left₀ (norm_nonneg _) hn 2))
  have h0 := h _ hu
  rw [map_sub,hx,sub_zero,real_inner_comm (A u)] at h0
  rw [h0]
  exact energy_cross (A u) (A z) rfl hs le_rfl

theorem Band.direction (F : Band A B M g) (hg : 0 < g) (hx : A x = 0)
    (hy : B y = 0) (hn : ‖y‖ = 1) :
    ∃ u, ⟪x,u⟫_ℝ = 0 ∧ ⟪u,y⟫_ℝ = M ∧ ‖u‖^2 ≤ M/g ∧ ‖A u‖^2 = M := by
  obtain ⟨u,hu,he,h⟩ := F.inverse y hy
  rw [hn,one_pow,mul_one] at he
  exact ⟨u,hu x hx,by rw [h _ hu,real_inner_self_eq_norm_sq,he],
    (le_div_iff₀ hg).mpr (by rw [mul_comm,← he];exact F.gap _ hu),he⟩

/-- The angle of the two kernels is attained. -/
structure Contact (A B : H →ₗ[ℝ] K) (c : ℝ) : Prop where
  max : ∀ x y, A x = 0 → B y = 0 → ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ⟪x,y⟫_ℝ ≤ c
  exact_pair : ∃ x y, A x = 0 ∧ B y = 0 ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x,y⟫_ℝ = c

theorem band_lower (F : Band A B M g) (G : Band B A M g) (D : Contact A B c)
    (hp : 0 < p) (hq : 0 < q) (ht : p+q=1) (hs : 0 < s)
    (hm : 0 < M) (hg : 0 < g) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hr : c+s ≤ ⟪x,y⟫_ℝ) :
    1-2*loss p q s M g 0 ≤ ratio p q s M (mean p q (‖A x‖^2) (‖B y‖^2)) := by
  obtain ⟨x₀,h₁,h₂,h₃,h₄⟩ := F.projected hx
  obtain ⟨y₀,k₁,k₂,k₃,k₄⟩ := G.projected hy
  have h5 := F.cross hm.le k₁ k₃ h₁ h₂
  have k5 := G.cross hm.le h₁ h₃ k₁ k₂
  rw [real_inner_comm] at k5
  refine onset_projection (c:=c) hp hq ht hs hm hg le_rfl ?_ ?_ h₄ k₄ h5 k5
  · rw [add_zero]
    exact D.max _ _ h₁ k₁ h₃ k₃
  · simpa only [add_sub_cancel] using hr

end ModularTime.Gowdy.LocalClock
