import RetardedField

/-! # Metric and scalar contributions to the second local variation

Both smearing profiles are fixed before varying. The inverse square
root of the metric volume in the half-lapse is varied each time.
-/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000


def B (a b : L) : L := region.space.dir (flux a) b

theorem B_symm (a b : L) : B a b = B b a := by
  change dot (applyVec metric.dens (grad region.space a)) (grad region.space b) =
    dot (applyVec metric.dens (grad region.space b)) (grad region.space a)
  have hs : Sym metric.dens :=
    fun i j => congrArg (metric.v * ·) (metric.sb i j)
  rw [dot_comm,dot_sym hs,dot_comm]

theorem B_mul_r (a b d : L) : B a (b*d) = b * B a d + d * B a b :=
  region.space.dir_mul _ _ _

theorem B_mul_l (a b d : L) : B (a*b) d = a * B b d + b * B a d := by
  rw [B_symm,B_mul_r,B_symm d b,B_symm d a]

theorem lap_mul (a b : L) : lap (a*b) = a * lap b + b * lap a + 2 * B a b := by
  rw [lap_product]
  change a * lap b + B b a + (b * lap a + B a b) = _
  rw [B_symm b a]
  ring

theorem V_flux (f : R) (h : L) (i : I) :
    V f (flux h i) = chi f * flux h i + flux (V f h) i := by
  simp only [flux,applyVec,grad,map_sum,V_mul,V_dens,V_space,
    mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

theorem V_lap (f : R) (h : L) : V f (lap h) =
    chi f * lap h + B h (chi f) + lap (V f h) := by
  simp only [B,lap,Electric.Chart.div,Electric.Chart.dir,map_sum,V_space,V_flux,map_add,
    Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib,Finset.mul_sum]

theorem V_B (f : R) (a b : L) : V f (B a b) =
    chi f * B a b + B (V f a) b + B a (V f b) := by
  simp only [B,Electric.Chart.dir,map_sum,V_space,V_mul,V_flux,add_mul,
    mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

theorem V_two (f : R) : V f 2 = 0 := d_two (A := L) (V f)
theorem V_four (f : R) : V f 4 = 0 := d_four (A := L) (V f)
theorem V_neg (f : R) (a : L) : V f (-a) = -V f a := map_neg (V f) a
theorem V_three (f : R) : V f 3 = 0 := by
  rw [show (3:L) = 2+1 by ring,map_add,V_two,Derivation.map_one_eq_zero,zero_add]

theorem V_eight (f : R) : V f 8 = 0 := by
  rw [show (8:L) = 4+4 by ring,map_add,V_four,zero_add]

theorem V_h (f : R) : V f (half L) = 0 := V_const f _

theorem grad_eq (u : Interaction) :
    metric.v * metric.normGrad u.localState.rest = B scalar scalar := by
  simp only [Metric.normGrad,Interaction.localState,State.rest,pair,outer,grad,
    B,Electric.Chart.dir,flux,applyVec,Metric.dens,Pi.smul_apply,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def geom (s : R) : L := -(2 * Half.lapse s * Conformal.curvature)
def matter (s : R) : L := Half.lapse s * B scalar scalar
def localTerm (u : Interaction) (Λ : ℝ) (s : R) : L :=
  2 * Half.lapse s * metric.v * (constR L (2*Λ) + u.val)

theorem split (u : Interaction) (Λ : ℝ) (s : R) :
    2 * Half.halfU u Λ s = geom s + matter s + localTerm u Λ s := by
  have h := energy_split u Λ
  rw [grad_eq] at h
  rw [Half.halfU,eq_sub_of_add_eq h]
  have he : (2:L) * half L = 1 := two_half (R := L)
  calc
    _ = geom s + matter s + localTerm u Λ s +
        Half.lapse s * B scalar scalar * (2 * half L - 1) := by
          unfold geom matter localTerm
          ring
    _ = _ := by rw [he]; ring

theorem V_geom (f s : R) : V f (geom s) =
    Half.lapse s * (chi f * Conformal.curvature + 8 * lap (chi f)) := by
  rw [geom,V_neg,V_mul,V_mul,V_two,V_lapse,V_curvature]
  have h : (2:L) * half L = 1 := two_half (R := L)
  calc
    _ = Half.lapse s * (chi f * Conformal.curvature + 8 * lap (chi f)) +
        3 * Half.lapse s * chi f * Conformal.curvature * (2 * half L - 1) := by ring
    _ = _ := by rw [h]; ring

theorem V_matter (f s : R) : V f (matter s) =
    Half.lapse s * (-(half L * chi f * B scalar scalar) + 2 * B (psi f) scalar) := by
  rw [matter,V_mul,V_lapse,V_B,V_scalar,B_symm scalar (psi f)]
  have h : (2:L) * half L = 1 := two_half (R := L)
  calc
    _ = Half.lapse s * (-(half L * chi f * B scalar scalar) + 2 * B (psi f) scalar) -
        Half.lapse s * chi f * B scalar scalar * (2 * half L - 1) := by ring
    _ = _ := by rw [h]; ring

#print axioms V_B
#print axioms V_lap
#print axioms split
#print axioms V_geom
#print axioms V_matter
end ADM.Quantum.Retarded
