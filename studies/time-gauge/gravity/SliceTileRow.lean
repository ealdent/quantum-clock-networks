import SliceTileSkew

/-! # Auxiliary translation modes cancel the weighted physical bracket outside the cone -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
open scoped InnerProduct Real
open Pair LocalAction.Torus
variable {E H K : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {G : ℝ → Op E} {δ r t a R : ℝ} {n : ℕ} {p : ℤ × ℤ} {x y : X}
variable (f : Factors G H) (P : Packets H K)

/-- A single component of the auxiliary amplitude. -/
def row (δ t : ℝ) (x : X) (e : Edge) : E →L[ℂ] K :=
  (P.Z (radius δ e.1) x).comp (part f e.1 e.2 t)

theorem row_apply (δ t : ℝ) (x : X) (e : Edge) (v : E) :
    row f P δ t x e v = P.Z (radius δ e.1) x (part f e.1 e.2 t v) := rfl

theorem row_zero (δ : ℝ) (x : X) (h : p ∉ strip n t) :
    row f P δ t x (n,p) = 0 := by
  unfold row
  dsimp only
  rw [part_zero f (show ¬live n p t from fun h' => h h'.mem)]
  exact ContinuousLinearMap.comp_zero _

theorem row_move (δ t : ℝ) (x d : X) (e : Edge) (v : E) :
    P.U d (row f P δ t x e v) = row f P δ t (d+x) e v :=
  P.move _ _ _ _

theorem row_cont (δ : ℝ) (x : X) (e : Edge) :
    Continuous (fun t => row f P δ t x e) := by
  unfold row
  exact continuous_const.clm_comp (part_cont f _ _)

theorem row_skew (hd : δ ≤ 1) (hs : max δ |r-t| < chord x y) (e : Edge) (v w : E) :
    ⟪row f P δ r x e v,row f P δ t y e w⟫_ℂ -
      ⟪row f P δ t y e v,row f P δ r x e w⟫_ℂ =
    -(piece r t e : ℂ)*⟪v,(G r*G t-G t*G r) w⟫_ℂ := by
  simp only [row_apply]
  rw [P.overlap,P.reverse _ x y,← mul_sub,part_skew]
  by_cases h : share e.1 e.2 r t = 0
  · simp [piece,h]
  rw [P.outside (radius_pos _ _) (radius_le hd _) (radius_small h hs)]
  simp [piece]
#print axioms row_apply
#print axioms row_zero
#print axioms row_move
#print axioms row_cont
#print axioms row_skew

end Mesh

end ADM.Slice
