import ADMLocalBrackets

/-! # Inverse metric and the dust clock gradient

The embedding T is an independent smooth profile. Metric derivatives
therefore hold T fixed. Spatial transport has a second contribution
from moving T, which accounts for the factor two in B_spatial.
-/
noncomputable section
namespace ADM.Quantum.Dust
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

def dot (T f : R) : L :=
  ∑ i, ∑ j, metric.b i j * region.constant (chart.d i T * chart.d j f)

def B (T : R) : L := dot T T

theorem read_dot (T f : R) (z : Q) :
    region.read z (dot T f) = pair (g z).b (outer (grad chart T) (grad chart f)) := by
  simp only [dot, map_sum, map_mul, Region.read_const, read_b, pair, outer, grad]

theorem dot_symm (T f : R) : dot T f = dot f T := by
  apply region.extForm
  intro z
  rw [read_dot, read_dot, pair_outer, pair_outer, ADM.dot_sym (g z).sb]

theorem dot_add (T f h : R) : dot T (f + h) = dot T f + dot T h := by
  simp only [dot, map_add, mul_add, Finset.sum_add_distrib]

theorem dot_smul (T f : R) (r : ℝ) : dot T (r • f) = r • dot T f := by
  simp only [dot, Derivation.map_smul, map_smul, mul_smul_comm, Finset.smul_sum]

theorem dot_const (T : R) (r : ℝ) : dot T (constR R r) = 0 := by
  simp only [dot, d_const, mul_zero, map_zero, Finset.sum_const_zero]

theorem B_const (r : ℝ) : B (constR R r) = 0 := dot_const _ _

theorem B_add (T f : R) (r : ℝ) :
    B (T + r • f) = B T + (2*r) • dot T f + r^2 • B f := by
  rw [B, dot_add, dot_smul, dot_symm _ T, dot_add, dot_smul, dot_symm (T + r • f) f,
    dot_add, dot_smul, dot_symm f T, B, B, pow_two, ← smul_smul r r, two_mul, add_smul, smul_add]
  abel

/-- The sign comes from differentiating b q = I in the local algebra. -/
theorem velocity_b (z : Q) (v : Fields J) (i j : I) :
    region.velocity z (metric.b i j) v =
      -(both (g z).b (unpack (project region.flip v)).1 i j) := by
  have hq : (region.prolong z v).tensor metric.q =
      jetT (g z).q (both (g z).q (both (g z).b (unpack (project region.flip v)).1)) := by
    rw [both_cancel _ _ (g z).reverse]
    funext a b
    exact Prod.ext (read_q z a b) (velocity_q z v a b)
  have hb := (region.prolong z v).inverse_j metric (g z) hq (read_b z)
  exact congrArg Prod.snd (congrFun (congrFun hb i) j)

theorem velocity_dot (T f : R) (z : Q) (v : Fields J) :
    region.velocity z (dot T f) v =
      pair (-(both (g z).b (unpack (project region.flip v)).1))
        (outer (grad chart T) (grad chart f)) := by
  simp only [dot, velocity_sum, Region.velocity_mul, Region.velocity_const, Region.read_const,
    velocity_b, mul_zero, add_zero, pair, outer, grad, Pi.neg_apply]

theorem project_scale (a : R) (v : Fields J) :
    project region.flip (Contact.fieldMult J a v) =
    Contact.fieldMult J a (project region.flip v) := by
  funext j
  change (2:ℝ)⁻¹ • (a * v j + a * v (region.flip j)) =
    a * ((2:ℝ)⁻¹ • (v j + v (region.flip j)))
  rw [← mul_add, mul_smul_comm]

private theorem neg_scale {S : Type} [CommRing S] (a : S) (u w : Tensor S) :
    pair (-(a • u)) w = a * pair (-u) w := by
  rw [← smul_neg, scale_pair]

theorem dot_ultra (T f : R) : Ultralocal (dot T f) := by
  intro z a v
  have h (w : Fields J) : (unpack (Contact.fieldMult J a w)).1 = a • (unpack w).1 := rfl
  rw [velocity_dot, velocity_dot, project_scale, h, both_mul, neg_scale]

theorem B_ultra (T : R) : Ultralocal (B T) := dot_ultra T T

theorem B_spatial (T : R) (X : Vec R) (z : Q) :
    chart.dir X (region.read z (B T)) =
      region.velocity z (B T) ((tangent X).X z) + 2 * region.read z (dot T (chart.dir X T)) := by
  rw [B, read_dot, read_dot, velocity_dot, tangent_X, project_pack _ (Symbol.v_sym _ _ _),
    unpack_pack, ← up_lie, ← (g z).inv_rate, scalar_drag, pair_add,
    pair_outer (g z).b, pair_outer (g z).b,
    ADM.dot_sym (g z).sb (grad chart (chart.dir X T)), two_mul]
  rfl

theorem shift_T (T f : R) (z : Q) :
    chart.dir ((g z).metricShift f T) T =
      f * region.read z (B T) - T * region.read z (dot T f) := by
  change ADM.dot ((g z).metricShift f T) (grad chart T) = _
  rw [B, read_dot, read_dot, pair_outer, pair_outer, ADM.dot_comm, Metric.metricShift,
    Metric.wedge, apply_sub, apply_mul, apply_mul, ADM.dot_sub, ADM.dot_mul, ADM.dot_mul]

#print axioms read_dot
#print axioms dot_symm
#print axioms B_add
#print axioms B_const
#print axioms velocity_b
#print axioms velocity_dot
#print axioms dot_ultra
#print axioms B_ultra
#print axioms B_spatial
#print axioms shift_T
end ADM.Quantum.Dust
