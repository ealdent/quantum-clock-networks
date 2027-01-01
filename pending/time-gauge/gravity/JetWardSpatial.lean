import JetWardNormal
import DensityCovADM

/-! # The exact spatial response of an arbitrary Lie family of half-lapse normals -/
noncomputable section
namespace ADM.Quantum.JetWard
open TorusSpace Wheeler HJ Half
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1160000

private theorem jacobi_left (D A B : Module.End ℂ Wave) :
    br D (br A B) = br (br D A) B + br A (br D B) := by
  apply LinearMap.ext
  intro p
  simp only [br_apply,LinearMap.add_apply,map_sub]
  abel

variable {ι : Type}

private theorem sum_left (S : Finset ι) (P : ι → Module.End ℂ Wave) (Q : Module.End ℂ Wave) :
    br (∑ i ∈ S, Complex.I • P i) Q = ∑ i ∈ S, Complex.I • br (P i) Q := by
  apply LinearMap.ext
  intro p
  simp only [br_apply,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,smul_sub,
    Finset.sum_sub_distrib]

private theorem sum_right (S : Finset ι) (Q : Module.End ℂ Wave) (P : ι → Module.End ℂ Wave) :
    br Q (∑ i ∈ S, Complex.I • P i) = ∑ i ∈ S, Complex.I • br Q (P i) := by
  apply LinearMap.ext
  intro p
  simp only [br_apply,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,smul_sub,
    Finset.sum_sub_distrib]

abbrev shift (t : R) := D (Positivity.axisShift 0 t)
def transport (t f : R) := t*d f + (1/2:ℝ) • (d t*f)

variable [DecidableEq ι] {u : Interaction} {Λ : ℝ} {S : Finset ι} {P : Ops ι}

/-- Each slot transports as a half density. All other slots stay fixed. -/
theorem LieFamily.covariant (h : LieFamily u Λ S P) (t : R) (f : ι → R) :
    br (shift t) (P f) = ∑ i ∈ S, Complex.I • P (Function.update f i (transport t (f i))) := by
  induction h with
  | normal i =>
    rw [Finset.sum_singleton,normalOp,normalOp,Function.update_self]
    have e := half_DH u Λ (f i) (Positivity.axisShift 0 t)
    rw [Positivity.axis_dir,DensityCov.axis_div] at e
    exact e
  | @bracket U V A B h g hd ih ik =>
    rw [join,jacobi_left,ih,ik,sum_left,sum_right,Finset.sum_union hd]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [join,g.support i (Finset.disjoint_left.mp hd hi)]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [join,h.support i (Finset.disjoint_left.mp hd.symm hi)]

def state (P : Ops ι) (f : ι → R) := P f seed

theorem LieFamily.on_seed (h : LieFamily u Λ S P) (t : R) (f : ι → R) :
    shift t (state P f) = Complex.I • ∑ i ∈ S, state P (Function.update f i (transport t (f i))) := by
  have e := LinearMap.congr_fun (h.covariant t f) seed
  rw [br_apply,shift,D_seed,map_zero,sub_zero,LinearMap.sum_apply] at e
  simp only [LinearMap.smul_apply,← Finset.smul_sum] at e
  exact e

theorem LieFamily.on_full [Fintype ι] (h : LieFamily u Λ Finset.univ P) (t : R) (f : ι → R) :
    shift t (state P f) = Complex.I • response (fun _ => 1/2) t (state P) f :=
  h.on_seed t f

#print axioms LieFamily.covariant
#print axioms LieFamily.on_seed
#print axioms LieFamily.on_full
end ADM.Quantum.JetWard
