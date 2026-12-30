import NormalWeights

/-! # Scalar readings and local force labels on the full metric space -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

def fieldTest (f : R) : L := region.constant f * scalar
def overlap (f g : R) : L := region.constant (f*g) * metric.w

def matter (a : L) (u : Interaction) (f : R) : L := a * (u.slope * region.constant f)
def metricCoeff (a : L) : Tensor L := fun i j => a * metric.b i j
def diagCoeff (a : L) : Tensor L := fun i j => a * region.constant (delta i j)
def spatialForce (A : Tensor L) (f : R) : L :=
  ∑ i, ∑ j, A i j * (region.space.d i scalar * region.constant (chart.d j f))

theorem scalar_mom (z : Q) (f : R) :
    region.mom z (fieldTest f) = pack (0,f) := by
  apply mom_of_symmetric _ _ _ (fun _ _ => rfl)
  intro u hu
  rw [fieldTest,Region.velocity_mul,Region.velocity_const,Region.read_const,zero_mul,zero_add,
    velocity_scalar,project_pack _ hu,unpack_pack,Symbol.test,Symbol.contract,zero_pair,zero_add]
  rfl

theorem velocity_field (z : Q) (f : R) (v : Fields J) :
    region.velocity z (fieldTest f) v = f * region.velocity z scalar v := by
  rw [fieldTest,Region.velocity_mul,Region.velocity_const,zero_mul,zero_add,Region.read_const]

theorem overlap_symbol (z : Q) (f h : R) :
    region.calculus.value z (Γ (fieldTest f) (fieldTest h)) =
      (1/2:ℝ) * region.calculus.value z (overlap f h) := by
  rw [gamma_at,region.euler,kernel_pairing,scalar_mom,scalar_mom,unpack_pack,unpack_pack,
    Symbol.test,Symbol.contract,zero_pair,zero_add,Symbol.A_eq,one_mul]
  change avg _ = _ * avg (region.read z (overlap f h))
  rw [overlap,map_mul (region.read z),Region.read_const,read_w,← smul_eq_mul (1/2:ℝ),← map_smul avg]
  apply congrArg avg
  apply eval_ext
  intro x
  simp only [map_smul,smul_eq_mul,map_mul,map_one]
  rw [show eval x (half R) = 1/2 from rfl]
  ring

theorem overlap_change (z : Q) (f h : R) :
    region.calculus.value z (Γ squareDensity (overlap f h)) =
      (3/4:ℝ) * avg (f*h) := by
  rw [gamma_step,overlap,Region.velocity_mul,Region.velocity_const,zero_mul,zero_add,
    Region.read_const,raise_w,mul_smul_comm,mul_one,map_smul,smul_eq_mul]

theorem matter_change (z : Q) {a b : L} {v : Fields J} (u : Interaction) (f : R)
    {c : ℝ} (h : region.velocity z a v = c • region.read z b) (hp : region.velocity z scalar v = 0) :
    region.velocity z (matter a u f) v = c • region.read z (matter b u f) := by
  simp only [matter,Region.velocity_mul,h,Chern.slope_field,hp,mul_zero,Region.velocity_const,
    zero_mul,add_zero,map_mul,smul_mul_assoc]

theorem force_change (z : Q) {A B : Tensor L} {v : Fields J} (f : R)
    {c : ℝ} (h : ∀ i j, region.velocity z (A i j) v = c • region.read z (B i j))
    (hp : region.velocity z scalar v = 0) :
    region.velocity z (spatialForce A f) v = c • region.read z (spatialForce B f) := by
  simp only [spatialForce,velocity_sum,Region.velocity_mul,h,Region.velocity_space,hp,
    map_zero,Region.velocity_const,zero_mul,mul_zero,add_zero,map_sum,map_mul,
    smul_mul_assoc,Finset.smul_sum]

theorem diag_change (z : Q) {a b : L} {v : Fields J} {c : ℝ}
    (h : region.velocity z a v = c • region.read z b) (i j : I) :
    region.velocity z (diagCoeff a i j) v = c • region.read z (diagCoeff b i j) := by
  rw [diagCoeff,diagCoeff,Region.velocity_mul,h,Region.velocity_const,mul_zero,add_zero,
    map_mul,smul_mul_assoc]

theorem flat_force (z : Q) (n : ℕ) :
    region.calculus.value z (spatialForce (diagCoeff 1) (mode n)) =
      (n:ℝ)^2 * region.calculus.value z (fieldTest (mode n)) := by
  change avg (region.read z _) = _ * avg (region.read z _)
  simp only [spatialForce,diagCoeff,map_sum (region.read z),map_mul,one_mul,Region.read_const,
    Region.read_space,read_scalar,fieldTest]
  rw [← mode_energy]
  apply congrArg avg
  simp [dot,grad,delta]

#print axioms scalar_mom
#print axioms velocity_field
#print axioms overlap_symbol
#print axioms overlap_change
#print axioms matter_change
#print axioms force_change
#print axioms diag_change
#print axioms flat_force
end ADM.Quantum.NormalField
