import TwoKinetic

/-! # The actual normal and structure operators on the enlarged test algebra -/
noncomputable section
namespace ADM.Quantum.Two
open TorusSpace Wheeler HJ Weight
open Half (generator halfH halfU subleading effective)
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1130000

variable {u : Interaction} (r : Independent u) (c Λ : ℝ) (N M : R)

theorem bare_eq : generator bare N = smearedHalf N := by
  simp [generator,bare,Interaction.const,constR]

theorem split_top : generator (effective u Λ) N =
    generator u N + (2*Λ) • generator bare N := by
  rw [bare_eq,generator,generator,effective,Interaction.plus,mul_add]
  change _ + smearedHalf N * algebraMap ℝ L (2*Λ) = _
  rw [Algebra.smul_def,mul_comm (smearedHalf N) (algebraMap ℝ L (2*Λ))]

theorem split_atom : atom (halfU u Λ N) =
    atom (subleading N) + (atom (generator u N) + ((2*Λ:ℝ):ℂ) • atom (generator bare N)) := by
  rw [Half.split_halfU,split_top,atom_add,atom_add,atom_smul]
  apply Subtype.ext
  funext z
  simp only [Submodule.coe_add,Pi.add_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
    Complex.real_smul,smul_eq_mul]

theorem potential_image :
    Image r c (atom (halfU u Λ N)) (((c+2*Λ:ℝ):ℂ) • HalfFock.field N) := by
  rw [split_atom,Complex.ofReal_add,add_smul]
  have h := (Image.lower r c (Half.subleading_low N)).add
    ((Image.mat r c (a := generator u N) rfl).add
      ((Image.geo r c (a := generator bare N) rfl).scale ((2*Λ:ℝ):ℂ)))
  rwa [zero_add] at h

theorem normal_image (p : Test u) :
    Image r c (halfH u Λ N p.val)
      (((c+2*Λ:ℝ):ℂ) • (HalfFock.field N * surface r c p)) := by
  rw [Half.halfH_base,LinearMap.add_apply]
  have h := (kinetic_zero r c N p).add ((potential_image r c Λ N).insert (Image.refl r c p))
  rwa [zero_add,smul_mul_assoc] at h

include r in
theorem normal_mem (p : Wave) (hp : p ∈ domain (Admits u)) :
    halfH u Λ N p ∈ domain (Admits u) :=
  (normal_image r 0 Λ N ⟨p,hp⟩).mem

def normalOp (N : R) : Module.End ℂ (Test u) :=
  (halfH u Λ N).restrict (p := domain (Admits u)) (normal_mem r Λ N)

theorem normal_at (p : Test u) :
    surface r c (normalOp r Λ N p) =
      ((c+2*Λ:ℝ):ℂ) • (HalfFock.field N * surface r c p) :=
  (normal_image r c Λ N p).eq _

theorem normal_zero (p : Test u) : surface r (-(2*Λ)) (normalOp r Λ N p) = 0 := by
  rw [normal_at,neg_add_cancel,Complex.ofReal_zero,zero_smul]

#print axioms split_top
#print axioms split_atom
#print axioms potential_image
#print axioms normal_image
#print axioms normal_mem
#print axioms normal_at
#print axioms normal_zero
end ADM.Quantum.Two
