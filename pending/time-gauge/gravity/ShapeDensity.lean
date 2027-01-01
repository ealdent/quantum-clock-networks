import ShapeCyclic

/-! Recover the true local density and its variation by arbitrary smearing tests. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048


/-- Local momentum tensor density of the integrated Chern–Simons label. -/
def P : Tensor L := (unpack (region.momenta Chern.label)).1

/-- Fourth power of the candidate reference half-density, without any roots. -/
def fourth : L := pair P (both metric.q P)

theorem read_P (z : Q) (i j : I) :
    region.read z (P i j) = Chern.cotangent z i j := rfl

theorem read_fourth (z : Q) :
    region.read z fourth = pair (Chern.cotangent z) (both (g z).q (Chern.cotangent z)) := by
  simp only [fourth,pair,both,map_mul,map_sum,read_q,read_P]

theorem fourth_nonneg (z : Q) (x : Point) : 0 ≤ eval x (region.read z fourth) := by
  rw [read_fourth]
  exact Chern.metric_norm_nonneg _ _ _

theorem fourth_pos (z : Q) (x : Point) (hx : atPoint (Chern.cotangent z) x ≠ 0) :
    0 < eval x (region.read z fourth) := by
  rw [read_fourth]
  exact Chern.metric_norm_pos _ _ _ hx

def density : L := metric.w * fourth

def smear (N : R) (a : L) := ofLabel (region.constant N * a)

theorem smear_at (N : R) (a : L) (z : Q) :
    (smear N a).val z = avg (N * region.read z a) := by
  change avg (region.read z (region.constant N * a)) = _
  rw [map_mul,Region.read_const]

theorem self_smear (N : R) : self N = smear N density := by
  apply Subtype.ext
  funext z
  rw [self,source,Chern.self_value,smear_at,density,map_mul (region.read z),read_w,read_fourth,mul_assoc]

theorem smear_velocity (N : R) (a : L) (z : Q) (v : Fields J) :
    region.calculus.pair (momentumAt z (smear N a)) v =
      avg (N * region.velocity z a v) := by
  rw [smear,momentumAt_label]
  change pairing (region.mom z _) v = _
  rw [← region.euler,Region.velocity_mul,Region.velocity_const,Region.read_const,zero_mul,zero_add]

theorem separate {a b : R} (he : ∀ f : R, avg (f*a) = avg (f*b)) : a = b := by
  apply sub_eq_zero.mp
  apply avg_square
  rw [mul_sub,map_sub,he,sub_self]

def scale (z : Q) (f : R) : Fields J := pack (f • (g z).q,0)

theorem volume_A (z : Q) (f : R) :
    (kernel f).A z (region.mom z metric.v) = (-1 / 4 : ℝ) • scale z f := by
  rw [kernel_A,metric_volume_mom,unpack_pack,volume_symbol,mul_one]
  funext j
  rcases j with _ | ⟨a,b⟩
  · exact (smul_zero (-1 / 4 : ℝ)).symm
  · change ((-1 / 4 : ℝ) • f) * (g z).q a b = (-1 / 4 : ℝ) • (f * (g z).q a b)
    rw [smul_mul_assoc]

theorem trace_velocity (f N : R) (a : L) (z : Q) :
    (pairAt f volume (smear N a)).val z =
      (-1/4:ℝ) * avg (N * region.velocity z a (scale z f)) := by
  rw [sym f,pairAt_eval,volume,momentumAt_label,normal_A]
  change region.calculus.pair _ ((kernel f).A z (region.mom z metric.v)) = _
  rw [volume_A,map_smul,smul_eq_mul,smear_velocity]

theorem scale_density (z : Q) (f : R) :
    region.velocity z density (scale z f) = (-3/2:ℝ) • (f * region.read z density) := by
  apply separate
  intro N
  have e := congrFun (congrArg Subtype.val (conformal_self f N)) z
  rw [self_smear,self_smear,trace_velocity,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul,smear_at,mul_comm f,mul_assoc] at e
  rw [mul_smul_comm,map_smul,smul_eq_mul]
  linarith

theorem move_density (z : Q) (X : Vec R) :
    region.velocity z density ((tangent X).X z) =
      densityRate chart X (region.read z density) := by
  apply separate
  intro N
  have e := congrFun (congrArg Subtype.val (shift_self X N)) z
  rw [self_smear,self_smear,shiftAt,directionAt_eval,smear_velocity,Submodule.coe_neg,
    Pi.neg_apply,smear_at] at e
  rw [e]
  exact (smear_density chart X integral (region.read z density) N).symm

#print axioms read_fourth
#print axioms fourth_nonneg
#print axioms self_smear
#print axioms scale_density
#print axioms move_density
end ADM.Quantum.ShapeTime
