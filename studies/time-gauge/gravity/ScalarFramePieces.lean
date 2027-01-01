import ScalarFrameBase

/-! # Five allowed scalar-degree shifts with an independently frozen lapse per output point -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

def scalarOffset (d : ℤ) : Prop := d = -2 ∨ d = 0 ∨ d = 2 ∨ d = 3 ∨ d = 4

def FiveOffsets (A : R → Op) : Prop :=
  ∀ (r : Q → R) (j : ℤ) (p : Wave), Eigen rho 1 j p →
    Spectrum 1 (fun k => scalarOffset (k-j))
      (fun s z => (A (r z) p).val (rescalar s z))

theorem FiveOffsets.single {A : R → Op} {d : ℤ} (hd : scalarOffset d)
    (h : ∀ r, ShiftsScalar d (A r)) : FiveOffsets A := by
  intro r j p hp
  have e : (fun s z => (A (r z) p).val (rescalar s z)) =
      (fun s => character 1 (d+j) s • (fun z => (A (r z) p).val z)) := by
    funext s z
    rw [← rho_eval,(h _).on_eigen hp]
    rfl
  rw [e]
  exact Spectrum.term _ (j := d+j) (by simpa only [add_sub_cancel_right] using hd)

theorem FiveOffsets.add {A B : R → Op} (ha : FiveOffsets A) (hb : FiveOffsets B) :
    FiveOffsets (fun r => A r + B r) := by
  intro r j p hp
  exact (ha r j p hp).add (hb r j p hp)

theorem shifts_kinetic (r : R) : ShiftsScalar (-2) (kinetic r) := by
  intro s p
  rw [character,Int.cast_neg,Int.cast_ofNat,one_mul]
  exact LinearMap.congr_fun (rho_kinetic s r) p

theorem shifts_gravity (r : R) : ShiftsScalar 0 (gravity r) := by
  intro s p
  rw [char_const,one_smul]
  exact LinearMap.congr_fun (rho_gravity s r) p

theorem shifts_source (Λ : ℝ) (r : R) : ShiftsScalar 0 (source Λ r) := by
  apply ShiftsScalar.scale
  apply ShiftsScalar.metric
  intro z p
  apply congrArg avg
  rw [Weight.smearedHalf,map_mul,Region.read_const,map_mul,Region.read_const]
  exact congrArg (r * ·) (fixed_sigma z p)

theorem shifts_gradient (r : R) : ShiftsScalar 2 (mult (gradTerm r)) := by
  apply ShiftsScalar.homogeneous
  intro s z
  have e : region.read (rescalar s z) (gradTerm r) =
      Real.exp (((2:ℤ):ℝ)*s) • region.read z (gradTerm r) := by
    rw [rescalar,fixed_gradient,← Real.exp_nat_mul]
    norm_num
  exact (congrArg avg e).trans (map_smul avg _ _)

theorem shifts_monomial (r : R) (n : ℕ) (x : ℝ) :
    ShiftsScalar (n:ℤ) (coeffOp x (monomial r n)) := by
  apply ShiftsScalar.scale
  apply ShiftsScalar.homogeneous
  intro s z
  have e : region.read (rescalar s z) (monomial r n) =
      Real.exp (((n:ℤ):ℝ)*s) • region.read z (monomial r n) := by
    rw [monomial_at,monomial_at,show sigma (rescalar s z) = sigma z from fixed_sigma _ _,
      rescalar_phi]
    apply eval_ext
    intro y
    simp only [map_mul,map_pow,map_smul,smul_eq_mul,mul_pow]
    rw [← Real.exp_nat_mul,Int.cast_natCast]
    ring
  exact (congrArg avg e).trans (map_smul avg _ _)

#print axioms FiveOffsets.single
#print axioms shifts_kinetic
#print axioms shifts_gravity
#print axioms shifts_gradient
#print axioms shifts_monomial

end ADM.Quantum.Response.Order
