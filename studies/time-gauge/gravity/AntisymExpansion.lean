import AntisymVariation

/-! # Exact expansion for all scaled antisymmetric probe commutators -/
noncomputable section
namespace ADM.Quantum.Response.Antisym
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

theorem chi_path (z : Q) (a : R) (t : ℝ) : region.read (path z t) (chi a) =
    Real.exp (-3*t) • region.read z (chi a) := by
  simp only [chi,Retarded.weight,map_mul,read_c,read_scalar,read_w,constR,AlgHom.commutes,
    path_phi,w_path,smul_mul_assoc,mul_smul_comm,smul_smul,← Real.exp_add]
  ring_nf

theorem leading_read (z : Q) (r s f a : R) :
    region.read z (leading r s f a) =
      a * nu z * HalfFock.transport (actual z r s) f := by
  rw [leading,map_mul,Half.read_lapse,read_lie]
  rfl

theorem leading_path (z : Q) (r s f a : R) (t : ℝ) : region.read (path z t) (leading r s f a) =
    Real.exp (-13/3*t) • region.read z (leading r s f a) := by
  have h (q : Q) : region.read q (Half.lapse a) = a * nu q := Half.read_lapse q a
  simp only [leading,map_mul,h,path_nu,lie_path,mul_smul_comm,smul_mul_assoc,smul_smul,
    ← Real.exp_add]
  ring_nf

theorem dir_chi (z : Q) (r s a : R) :
    region.read z (region.space.dir (xi r s) (chi a)) =
      chart.dir (actual z r s) (region.read z (chi a)) := by
  simp only [Electric.Chart.dir,map_sum,map_mul,Region.read_space,read_xi]

theorem dir_chi_path (z : Q) (r s a : R) (t : ℝ) :
    region.read (path z t) (region.space.dir (xi r s) (chi a)) =
      Real.exp (-19/3*t) • region.read z (region.space.dir (xi r s) (chi a)) := by
  rw [dir_chi,dir_chi,actual_path,chi_path]
  simp only [Electric.Chart.dir,Pi.smul_apply,Derivation.map_smul,smul_mul_assoc,
    mul_smul_comm,smul_smul,← Real.exp_add,← Finset.smul_sum]
  ring_nf

theorem correction_path (z : Q) (r s f a : R) (t : ℝ) :
    region.read (path z t) (correction r s f a) =
      Real.exp (-19/3*t) • region.read z (correction r s f a) := by
  have same : region.read (path z t) halfDensity * region.read (path z t) scalar =
      region.read z halfDensity * region.read z scalar := by
    rw [read_scalar,read_scalar]
    exact path_channel z t
  rw [correction_formula]
  simp only [map_mul,read_sub,map_ofNat,half,AlgHom.commutes,read_c,
    same,chi_path,lie_path,dir_chi_path,mul_smul_comm,smul_mul_assoc,smul_smul,
    ← Real.exp_add]
  have h (e : ℝ) (x y q : R) : (e • x - e • y) * q = e • ((x-y)*q) := by
    rw [← smul_sub,smul_mul_assoc]
  rw [show -10/3*t + -3*t = -19/3*t by ring]
  exact h _ _ _ _

theorem conj_homogeneous (t d : ℝ) (a : L)
    (h : ∀ z, region.read (path z t) a = Real.exp d • region.read z a) :
    conj t (mult a) = ex d • mult a := by
  rw [conj_mult]
  change mult _ = coeffOp (Real.exp d) a
  rw [← coeff_mult]
  apply mult_by_value
  intro z
  rw [pull_value,HJ.value_smul]
  exact (congrArg avg (h z)).trans (map_smul avg _ _)

def out (a : L) : Op := -Complex.I • mult a

theorem cross_eq (t : ℝ) (u : Interaction) (Λ : ℝ) (r s f n a : R) :
    cross (scaled t u Λ) r s f n a =
      ex (-4/3*t) • (out (leading r s f (n*a)) + ex (-2*t) • out (correction r s f (n*a))) := by
  rw [cross_conj,cross_base,split,mult_add,conj_smul,conj_add,
    conj_homogeneous t _ _ (fun z => leading_path z r s f (n*a) t),
    conj_homogeneous t _ _ (fun z => correction_path z r s f (n*a) t),
    smul_comm (ex (3*t)),smul_add,smul_smul,smul_smul,ex_add,ex_add,
    show 3*t + -13/3*t = -4/3*t by ring,show 3*t + -19/3*t = -10/3*t by ring,
    smul_add,smul_comm (-Complex.I),smul_comm (-Complex.I),out,out,
    smul_add,smul_smul (ex (-4/3*t)) (ex (-2*t)),ex_add,
    show -4/3*t + -2*t = -10/3*t by ring]

theorem cross_limit (u : Interaction) (Λ : ℝ) (r s f n a : R) :
    Reaches (fun t => ex (4/3*t) • cross (scaled t u Λ) r s f n a)
      (out (leading r s f (n*a))) := by
  simp only [cross_eq,smul_smul (ex (4/3*_)) (ex (-4/3*_)),ex_add,
    show ∀ t : ℝ, 4/3*t + -4/3*t = 0 by intro; ring,ex_zero,one_smul]
  simpa only [add_zero] using (Reaches.constant (out (leading r s f (n*a)))).add
    (Reaches.decay (by norm_num : (-2:ℝ) < 0) (out (correction r s f (n*a))))

#print axioms leading_path
#print axioms correction_path
#print axioms cross_eq
#print axioms cross_limit
end ADM.Quantum.Response.Antisym
