import ConformalCurvature

/-! # Curvature extraction, with both conformal smearings allowed to move -/
noncomputable section
namespace ADM.Quantum.Conformal
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000


/-- The polarized local second variation, corrected for the moving
smearing in the first derivative. -/
def polar (f h a : L) : L := Z f (Z h a) - Z (f*h) (Z 1 a) - Z (Z f h) a

/-- The half-density expression used for the ADM curvature test. -/
def extract (a : L) : L :=
  Z halfDensity (Z halfDensity a) - Z metric.v (Z 1 a) - (3/2:ℝ) • Z metric.v a

def gradient : L := region.space.dir (flux halfDensity) halfDensity

theorem Z_smul (c : ℝ) (f a : L) : Z (c • f) a = c • Z f a := by
  have e : field (c • f) = c • field f := by
    funext j
    rcases j with _ | ⟨i,k⟩
    · exact (smul_zero c).symm
    · change 2 * (c • f) * metric.q i k = c • (2 * f * metric.q i k)
      rw [mul_smul_comm,smul_mul_assoc]
  apply region.extForm
  intro z
  have h : region.atPoint z (c • field f) = c • region.atPoint z (field f) :=
    funext fun j => map_smul (region.read z) c (field f j)
  rw [read_Z,e,h,map_smul,map_smul,read_Z]

theorem Z_half_self : Z halfDensity halfDensity = (3/2:ℝ) • metric.v := by
  have h : (3:L) * half L = algebraMap ℝ L (3/2) := by
    rw [half,show (3/2:ℝ) = 3 * (1/2) by ring,map_mul,map_ofNat]
  rw [Z_half,h,mul_assoc,← pow_two,Half.half_sq,Algebra.smul_def]

theorem extract_eq (a : L) : extract a = polar halfDensity halfDensity a := by
  rw [extract,polar,Z_half_self,Z_smul,← pow_two,Half.half_sq]

theorem Z_flux (f h : L) (i : I) :
    Z f (flux h i) = f * flux h i + flux (Z f h) i := by
  simp only [flux,applyVec,grad,map_sum,Z_mul,Z_dens,Z_space,
    mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

theorem Z_lap (f h : L) :
    Z f (lap h) = f * lap h + region.space.dir (flux h) f + lap (Z f h) := by
  simp only [lap,Electric.Chart.div,Electric.Chart.dir,map_sum,Z_space,Z_flux,map_add,
    Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib,Finset.mul_sum]

theorem lap_product (f h : L) :
    lap (f*h) = f * lap h + region.space.dir (flux h) f +
      (h * lap f + region.space.dir (flux f) h) := by
  unfold lap flux
  rw [grad_mul,apply_add,apply_mul,apply_mul,Electric.Chart.div_add,
    Electric.Chart.div_mul,Electric.Chart.div_mul]

theorem lap_one : lap 1 = 0 := by
  simp only [lap,flux,applyVec,grad,Electric.Chart.div,
    Derivation.map_one_eq_zero,mul_zero,Finset.sum_const_zero,map_zero]

theorem Z_two (f : L) : Z f 2 = 0 := by
  simpa only [constR,map_ofNat] using Z_const f 2

theorem Z_four (f : L) : Z f 4 = 0 := by
  simpa only [constR,map_ofNat] using Z_const f 4

theorem Z_sub (f a b : L) : Z f (a-b) = Z f a - Z f b :=
  map_sub (Z f) a b

theorem polar_curvature (f h : L) :
    polar f h curvature = 4 * region.space.dir (flux f) h := by
  have h1 : Z 1 curvature = curvature := by rw [Z_curvature,lap_one]; ring
  rw [polar,h1,Z_curvature,Z_curvature,Z_curvature,Z_sub f (h*curvature) (4*lap h),Z_mul,
    Z_mul,Z_four,Z_curvature,Z_lap,lap_product]
  ring

theorem gradient_eq : gradient =
    ∑ i, ∑ j, metric.v * metric.b i j *
      region.space.d i halfDensity * region.space.d j halfDensity := by
  simp only [gradient,Electric.Chart.dir,flux,applyVec,grad,Metric.dens,Pi.smul_apply,
    smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem extract_curvature : extract curvature = 4 * gradient := by
  rw [extract_eq,polar_curvature,gradient]

#print axioms Z_half_self
#print axioms extract_eq
#print axioms Z_flux
#print axioms Z_lap
#print axioms polar_curvature
#print axioms gradient_eq
#print axioms extract_curvature
end ADM.Quantum.Conformal
