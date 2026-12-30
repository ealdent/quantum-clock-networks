import ModularTime.ThreeRecords

noncomputable section
namespace ModularTime.Three
open Set Submodule
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}

variable {A : Lab J H} {B : Lab J K} {e : J}
def run (A : Lab J H) : List (J × Bool) → H
  | [] => A.g
  | (i,b)::tail => A.ask i b (run A tail)

variable [CompleteSpace H] [CompleteSpace K] {w : H}

omit [CompleteSpace H] [CompleteSpace K] in
/-- An arbitrary real isometric intertwiner works for all records. -/
theorem run_map (W : H →ₗᵢ[ℝ] K) (g : W A.g = B.g)
    (pass : ∀ i x, W (A.P i x) = B.P i (W x)) (l : List (J × Bool)) :
    W (run A l) = run B l := by
  induction l with
  | nil => exact g
  | cons head l ih =>
    rcases head with ⟨i,b⟩
    cases b <;> simp [run,Lab.ask,pass,ih]

theorem all_lengths (R : Rich A w e) (s : Same A B e) (l : List (J × Bool)) :
    ‖run A l‖^2 = ‖run B l‖^2 := by
  obtain ⟨W,g,p⟩ := three R s
  rw [← run_map W g p,W.norm_map]

omit [CompleteSpace K] in
theorem missing_component (R : Rich A w e) (W : H →ₗᵢ[ℝ] K)
    (u : ‖w‖ = 1) (z : K) (p : ∀ i, ⟪W (A.v i),z⟫_ℝ = 0) (x : H) :
    ⟪W x,z⟫_ℝ = ⟪W w,z⟫_ℝ * ⟪x,w⟫_ℝ := by
  let T : H →ₗ[ℝ] ℝ := (innerₛₗ ℝ z).comp W.toLinearMap
  have q : EqOn T (0 : H →ₗ[ℝ] ℝ) (range A.v) := by
    rintro _ ⟨i,rfl⟩
    change ⟪z,W (A.v i)⟫_ℝ = 0
    rw [real_inner_comm,p]
  have f : EqOn (fun x => ⟪z,W x⟫_ℝ) (fun _ => (0:ℝ))
      (span ℝ (range A.v) : Set H) := LinearMap.eqOn_span q
  have m : ⟪x-⟪x,w⟫_ℝ • w,w⟫_ℝ = 0 := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,u]
    ring
  have k := f.closure (continuous_const.inner W.continuous) continuous_const (R.perp m)
  rw [map_sub,map_smul,inner_sub_right,real_inner_smul_right,
    real_inner_comm (W x) z,real_inner_comm (W w) z,sub_eq_zero,mul_comm] at k
  exact k

/-- Only one real scalar is left for the imaginary part of every word. -/
theorem scalar (R : Rich A w e) (s : Same A B e) (u : ‖w‖ = 1)
    (z : K) (v : ‖z‖ = 1) (p : ∀ i, ⟪B.v i,z⟫_ℝ = 0) :
    ∃ c : ℝ, |c| ≤ 1 ∧ ∀ l : List (J × Bool),
      ⟪run B l,B.g⟫_ℝ = ⟪run A l,A.g⟫_ℝ ∧ ⟪run B l,z⟫_ℝ = c * ⟪run A l,w⟫_ℝ := by
  obtain ⟨W,g,a⟩ := three R s
  refine ⟨⟪W w,z⟫_ℝ,?_,fun l => ?_⟩
  · simpa only [W.norm_map,u,v,mul_one] using abs_real_inner_le_norm (W w) z
  rw [← run_map W g a,← g,W.inner_map_map]
  exact ⟨rfl,missing_component R W u z
    (fun i => by rw [Lab.v,a,g]; exact p i) _⟩
end ModularTime.Three
