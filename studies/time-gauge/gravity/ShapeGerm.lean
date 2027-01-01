import ShapeDilation

/-! Locality at the level of directional responses. This verifies the
hypothesis for every local expression in the ADM density language. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology


def SameNear (x : Point) (u v : Fields J) : Prop :=
  ∀ j, ∀ᶠ y in 𝓝 x, eval y (u j) = eval y (v j)

def LocalResponse (x : Point) (D : Fields J → R) : Prop :=
  ∀ u v, SameNear x u v → eval x (D u) = eval x (D v)

private theorem same_project {x : Point} {u v : Fields J} (h : SameNear x u v) :
    SameNear x (project region.flip u) (project region.flip v) := by
  intro j
  filter_upwards [h j,h (region.flip j)] with y hy hy'
  change eval y ((2:ℝ)⁻¹ • (u j + u (region.flip j))) =
    eval y ((2:ℝ)⁻¹ • (v j + v (region.flip j)))
  rw [map_smul,map_smul,map_add,map_add,hy,hy']

private theorem same_change (z : Fields J) {x : Point} {u v : Fields J}
    (h : SameNear x u v) (a : Density J) :
    (fun y => eval y (Density.atField z (Density.change (Density.fixed u) a))) =ᶠ[𝓝 x]
      (fun y => eval y (Density.atField z (Density.change (Density.fixed v) a))) := by
  induction a with
  | coeff => exact EventuallyEq.rfl
  | coord j => exact h j
  | plus _ _ ih ik =>
    filter_upwards [ih,ik] with y hy hy'
    simp only [Density.change,Density.atField,map_add,hy,hy']
  | times _ _ ih ik =>
    filter_upwards [ih,ik] with y hy hy'
    simp only [Density.change,Density.atField,map_add,map_mul,hy,hy']
  | spatial i _ ih =>
    filter_upwards [ih.fderiv (𝕜:=ℝ)] with y hy
    simp only [Density.change,Density.atField,d_eval,hy]
  | invSqrt _ ih =>
    filter_upwards [ih] with y hy
    simp only [Density.change,Density.atField,map_mul,hy]

theorem velocity_local (z : Q) (a : L) (x : Point) :
    LocalResponse x (region.velocity z a) := by
  intro u v h
  rw [Region.velocity,LinearMap.comp_apply,LinearMap.comp_apply,
    Density.tangent_eq,Density.tangent_eq]
  exact (same_change z.val (same_project h) (region.expr a)).eq_of_nhds

/-- Two-sided germ locality on the actual chart of definition. -/
def Germwise (U : Q → Prop) (F : Q → R) : Prop :=
  ∀ x z y, U z → U y → SameNear x z.val y.val → eval x (F z) = eval x (F y)

private theorem same_valid {x : Point} {u v : Fields J} (h : SameNear x u v)
    (a : Density J) (hu : Density.Valid u a) (hv : Density.Valid v a) :
    (fun y => eval y (Density.atField u a)) =ᶠ[𝓝 x]
      (fun y => eval y (Density.atField v a)) := by
  induction a with
  | coeff => exact EventuallyEq.rfl
  | coord j => exact h j
  | plus _ _ ih ik =>
    filter_upwards [ih hu.1 hv.1,ik hu.2 hv.2] with y hy hy'
    simp only [Density.atField,map_add,hy,hy']
  | times _ _ ih ik =>
    filter_upwards [ih hu.1 hv.1,ik hu.2 hv.2] with y hy hy'
    simp only [Density.atField,map_mul,hy,hy']
  | spatial i _ ih =>
    filter_upwards [(ih hu hv).fderiv (𝕜:=ℝ)] with y hy
    simp only [Density.atField,d_eval,hy]
  | invSqrt _ ih =>
    filter_upwards [ih hu.1 hv.1] with y hy
    simp only [Density.atField,Density.root_eval hu.2,Density.root_eval hv.2,hy]

theorem read_germ (a : L) {x : Point} {z y : Q} (h : SameNear x z.val y.val) :
    eval x (region.read z a) = eval x (region.read y a) := by
  rw [← region.expr_eval,← region.expr_eval a y]
  exact (same_valid h _ (region.valid_expr a z) (region.valid_expr a y)).eq_of_nhds

theorem reference_germ : Germwise Regular reference := by
  intro x z y hz hy h
  rw [reference,reference,Two.root_at (root_pos hz),Two.root_at (root_pos hy),
    Two.root_at hz,Two.root_at hy,read_germ fourth h]

theorem clock_germ (r : ℝ) : Germwise Regular (clock r) := by
  intro x z y hz hy h
  rw [clock_eval r hz,clock_eval r hy,read_germ fourth h,← read_v z,← read_v y,read_germ metric.v h]

theorem germ_moves {U : Q → Prop} {F : Q → R} (hf : Germwise U F) {z : Q}
    (ho : ∀ w, ∀ᶠ t in 𝓝 (0:ℝ), U (region.move z w t))
    {x : Point} {u v : Fields J} (h : SameNear x u v) :
    (fun t => eval x (F (region.move z u t))) =ᶠ[𝓝 (0:ℝ)]
      (fun t => eval x (F (region.move z v t))) := by
  filter_upwards [ho u,ho v,region.near _ z.property u,region.near _ z.property v]
    with t hu hv tu tv
  refine hf x _ _ hu hv ?_
  rw [Region.move,Region.move,dif_pos tu,dif_pos tv]
  intro j
  filter_upwards [same_project h j] with y hy
  change eval y (z.val j + t • project region.flip u j) =
    eval y (z.val j + t • project region.flip v j)
  rw [map_add,map_add,map_smul,map_smul,hy]

#print axioms velocity_local
#print axioms reference_germ
#print axioms clock_germ
#print axioms germ_moves
end ADM.Quantum.ShapeTime
