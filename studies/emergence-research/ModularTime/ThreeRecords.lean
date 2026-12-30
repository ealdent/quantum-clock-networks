import ModularTime.RowLift

noncomputable section
namespace ModularTime.Three
open Set Submodule
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}

variable {A : Lab J H} {B : Lab J K} {e : J}
/-- If two isometries give a correct mixed inner product on a pair
whose sum they identify, each map agrees separately on the pair. -/
theorem missing_pair (W U : H →ₗᵢ[ℝ] K) (x y : H)
    (a : W (x+y) = U (x+y)) (b : ⟪W x,U y⟫_ℝ = ⟪x,y⟫_ℝ) :
    W x = U x := by
  have d := congrArg (fun z => ⟪W x,z⟫_ℝ) a
  dsimp only at d
  rw [W.inner_map_map,inner_add_right,map_add,inner_add_right,b,
    add_left_inj] at d
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real,W.norm_map,U.norm_map,← d,real_inner_self_eq_norm_sq]
  ring

variable [CompleteSpace H] {w : H} {i j : J}

theorem same_lift (R : Rich A w e) (s : Same A B e) (p : Edge A w i j)
    {W U : H →ₗᵢ[ℝ] K} (f : Lift A B i W) (g : Lift A B j U) : W = U := by
  have eq : ∀ k, W (A.v k) = U (A.v k) := fun k => (f.on_v k).trans (g.on_v k).symm
  apply R.ext eq p
  apply missing_pair W U _ (A.row j i)
  · apply R.on_perp eq
    rw [inner_add_left,R.anti]
  rw [f.on_row,g.on_row]
  exact (s.reverse i j).symm

variable [CompleteSpace K]

theorem Lift.reach (R : Rich A w e) (s : Same A B e)
    {W : H →ₗᵢ[ℝ] K} (f : Lift A B i W) (path : Relation.ReflTransGen (Edge A w) i j) :
    Lift A B j W := by
  induction path with
  | refl => exact f
  | @tail x y _ p ih =>
    by_cases a : y = e
    · subst y
      exact ⟨f.on_v,fun k => by simp only [Lab.row,s.left,s.right,f.on_v]⟩
    obtain ⟨U,g⟩ := lift_map R s a
    rwa [same_lift R s p ih g]

/-- Three measurements, no dimension bound on the alternative.
The result intertwines the actual tests on the whole reference space. -/
theorem three (R : Rich A w e) (s : Same A B e) :
    ∃ W : H →ₗᵢ[ℝ] K, W A.g = B.g ∧ ∀ i x, W (A.P i x) = B.P i (W x) := by
  obtain ⟨r,u,h⟩ := R.connected
  obtain ⟨W,f⟩ := lift_map R s u
  refine ⟨W,?_,fun i x => ?_⟩
  · simpa only [Lab.v,s.left,s.right] using f.on_v e
  by_cases p : i = e
  · subst i; rw [s.left,s.right]
  exact (f.reach R s (h i p)).pass R p x
end ModularTime.Three
