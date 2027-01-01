import HalfLapseBase

/-!
# Transport and ultralocality of volume powers

If the coefficient has density weight −r, the external lapse has
weight r. The transport equation is verified before integration.
-/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 195000
set_option maxHeartbeats 950000

def rate (r : ℝ) (X : Vec R) (N : R) : R :=
  chart.dir X N + r • (chart.div X * N)

structure DensityFactor (F : L) (r : ℝ) : Prop where
  ultra : Ultralocal F
  move : ∀ X : Vec R, Transport X F (region.constant (r • chart.div X) * F)

variable {F G : L} {r s : ℝ}

theorem DensityFactor.mul (hF : DensityFactor F r) (hG : DensityFactor G s) :
    DensityFactor (F*G) (r+s) := by
  constructor
  · intro z a u
    rw [Region.velocity_mul,Region.velocity_mul,hF.ultra,hG.ultra]
    ring
  · intro X
    have h := (hF.move X).mul (hG.move X)
    rw [add_smul,map_add]
    convert h using 1
    ring

theorem constant_density : DensityFactor 1 0 := by
  constructor
  · intro z a u
    have h (v : Fields J) : region.velocity z 1 v = 0 := by
      simpa only [map_one] using region.velocity_const z v 1
    rw [h,h,mul_zero]
  · intro X
    simpa only [zero_smul,map_zero,zero_mul,map_one,dir_one] using
      (Transport.const (X := X) 1)

theorem DensityFactor.pow (hF : DensityFactor F r) (n : ℕ) :
    DensityFactor (F^n) ((n:ℝ)*r) := by
  induction n with
  | zero => simpa only [pow_zero,Nat.cast_zero,zero_mul] using constant_density
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hF

private theorem root_relation (hp : ∀ z x, 0 < eval x (region.read z F)) (z : Q) :
    region.read z (region.invRoot F hp) ^ 2 * region.read z F = 1 := by
  apply eval_ext
  intro x
  rw [map_mul,map_pow,map_one,Region.read_root,Density.root_eval (hp z),
    inv_pow,Real.sq_sqrt (hp z x).le,inv_mul_cancel₀ (hp z x).ne']

/-- Inverse square roots reverse the sign and halve the weight. -/
theorem DensityFactor.invRoot (hF : DensityFactor F r)
    (hp : ∀ z x, 0 < eval x (region.read z F)) :
    DensityFactor (region.invRoot F hp) (-r/2) := by
  constructor
  · intro z a u
    rw [Region.velocity_root,Region.velocity_root,hF.ultra,mul_left_comm]
  · intro X z
    have h := root_relation hp z
    have d : chart.dir X (region.read z (region.invRoot F hp)) =
        ((-1/2:ℝ) • (region.read z (region.invRoot F hp) ^ 3)) *
          chart.dir X (region.read z F) := by
      simp only [Electric.Chart.dir,JetVariation.spatial_root h,Finset.mul_sum,mul_left_comm]
    rw [d,hF.move X z,Region.velocity_root,map_mul,map_mul,Region.read_const,Region.read_const]
    apply eval_ext
    intro x
    have e := congrArg (eval x) h
    simp only [map_mul,map_smul,map_pow,map_add,map_one,smul_eq_mul] at e ⊢
    linear_combination -(r * eval x (chart.div X) * eval x (region.read z (region.invRoot F hp)) / 2) * e

private theorem project_mul (a : R) (v : Fields J) :
    project region.flip (Contact.fieldMult J a v) =
      Contact.fieldMult J a (project region.flip v) := by
  funext j
  change (2:ℝ)⁻¹ • (a * v j + a * v (region.flip j)) =
    a * ((2:ℝ)⁻¹ • (v j + v (region.flip j)))
  rw [← mul_add,mul_smul_comm]

theorem volume_density : DensityFactor metric.v (-1) := by
  constructor
  · intro z a v
    have e (u : Fields J) : (unpack (Contact.fieldMult J a u)).1 = a • (unpack u).1 := rfl
    rw [velocity_v,velocity_v,project_mul,e,both_mul,Metric.dv,Metric.dv,pair_mul]
    ring
  · intro X z
    rw [read_v,map_mul,Region.read_const,read_v,velocity_v,tangent_X,
      project_pack _ (Symbol.v_sym _ _ _),unpack_pack,neg_one_smul]
    change chart.dir X (g z).v = -(chart.div X) * (g z).v + (g z).dv ((g z).shiftT X)
    rw [Metric.vol_rate,densityRate]
    ring

theorem factor_density : DensityFactor factor (1/2) := by
  rw [factor_eq]
  have h : ∀ z x, 0 < eval x (region.read z metric.v) := by
    intro z x
    rw [read_v]
    exact g_positive z x
  simpa only [neg_neg] using volume_density.invRoot h

theorem reciprocal_density : DensityFactor metric.w 1 := by
  rw [← factor_sq]
  simpa using factor_density.pow 2

theorem factor_ultra : Ultralocal factor := factor_density.ultra

theorem DensityFactor.transport (hF : DensityFactor F r) (X : Vec R) (N : R) :
    Transport X (region.constant N * F) (region.constant (rate r X N) * F) := by
  have h := (Transport.const N).mul (hF.move X)
  rw [rate,← smul_mul_assoc,map_add,map_mul]
  convert h using 1
  ring

theorem lapse_transport (X : Vec R) (N : R) :
    Transport X (lapse N) (lapse (rate (1/2) X N)) :=
  factor_density.transport X N

#print axioms DensityFactor.mul
#print axioms DensityFactor.pow
#print axioms DensityFactor.invRoot
#print axioms volume_density
#print axioms factor_density
#print axioms reciprocal_density
#print axioms factor_ultra
#print axioms DensityFactor.transport
#print axioms lapse_transport
end ADM.Quantum.Half
