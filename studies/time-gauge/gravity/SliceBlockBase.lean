import SliceReductionFixed
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Physical and auxiliary summands -/
noncomputable section
namespace ADM.Slice.Block
open Pair ContinuousLinearMap
open Reduction (Fixed Moves)
open scoped InnerProduct InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1200000

variable {E F : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {U : X → F →ₗᵢ[ℂ] F}

abbrev Full (E F : Type) := WithLp 2 (E × F)
def join (x : E) (y : F) : Full E F := WithLp.toLp 2 (x,y)

omit [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] in
theorem join_sq (x : E) (y : F) : ‖join x y‖^2 = ‖x‖^2 + ‖y‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

theorem join_inner (x v : E) (y w : F) :
    ⟪join x y,join v w⟫_ℂ = ⟪x,v⟫_ℂ + ⟪y,w⟫_ℂ := rfl

def J (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] : E →ₗᵢ[ℂ] Full E F where
  toFun x := join x 0
  map_add' x y := by
    change join (x+y) 0 = join (x+y) ((0:F)+0)
    rw [add_zero]
  map_smul' c x := by
    change join (c • x) 0 = join (c • x) (c • (0:F))
    rw [smul_zero]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [join_sq]

def T (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : X → F →ₗᵢ[ℂ] F) (d : X) : Full E F →ₗᵢ[ℂ] Full E F where
  toFun v := join v.ofLp.1 (U d v.ofLp.2)
  map_add' v w := by
    change join _ (U d (v.ofLp.2 + w.ofLp.2)) = _
    rw [map_add]; rfl
  map_smul' c v := by
    change join _ (U d (c • v.ofLp.2)) = _
    rw [map_smul]; rfl
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖join v.ofLp.1 (U d v.ofLp.2)‖^2 = _
    rw [join_sq,(U d).norm_map,WithLp.prod_norm_sq_eq_of_L2]
    rfl

theorem J_apply (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] (v : E) :
    J E F v = join v (0:F) := rfl

theorem T_apply (U : X → F →ₗᵢ[ℂ] F) (d : X) (v : Full E F) :
    T E U d v = join v.ofLp.1 (U d v.ofLp.2) := rfl

section
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem T_zero (hz : U 0 = LinearIsometry.id) : T E U 0 = LinearIsometry.id := by
  apply LinearIsometry.ext
  intro v
  rw [T_apply,hz]
  rfl

theorem T_add (ha : ∀ d x, U (d+x) = (U d).comp (U x)) (d x : X) :
    T E U (d+x) = (T E U d).comp (T E U x) := by
  apply LinearIsometry.ext
  intro v
  rw [T_apply,ha]
  rfl

theorem T_continuous (hc : ∀ y, Continuous (fun d => U d y)) (v : Full E F) :
    Continuous (fun d => T E U d v) :=
  (WithLp.prod_continuous_toLp 2 E F).comp (continuous_const.prodMk (hc v.ofLp.2))

theorem fixed (hU : ∀ y, (∀ d, U d y = y) → y = 0) : Fixed (J E F) (T E U) := by
  constructor
  · intro d v
    change join v (U d 0) = join v 0
    rw [map_zero]
  · intro v hv
    have h : v.ofLp.2 = 0 := hU _ (fun d =>
      congrArg (fun w : Full E F => w.ofLp.2) (hv d))
    exact ⟨v.ofLp.1,show join _ 0 = v by rw [← h]; rfl⟩
end

variable [CompleteSpace E] [CompleteSpace F]

theorem J_adj (v : Full E F) :
    ((J E F).toContinuousLinearMap†) v = v.ofLp.1 := by
  apply ext_inner_left ℂ
  intro w
  rw [adjoint_inner_right]
  change ⟪w,v.ofLp.1⟫_ℂ + ⟪(0:F),v.ofLp.2⟫_ℂ = _
  rw [inner_zero_left,add_zero]

#print axioms fixed
#print axioms T_add
#print axioms T_continuous
#print axioms J_adj
end ADM.Slice.Block
