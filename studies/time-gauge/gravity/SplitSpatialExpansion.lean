import SplitSpatialModes

/-! # The actual spatial stencil in Hartley coordinates -/
noncomputable section
namespace ADM.SplitWick.Domain.Spatial
open TorusSpace SplitADM Grid Wave
open Wave.Cube (Frequency)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

abbrev Idx (T : Finset Frequency) := ↥T × Slot

variable {T : Finset Frequency}

def globalMode (a : Idx T) : Mode := (a.1,a.2)
def label (a : Idx T) (p : Bool) : Label (↥T) Slot := (a.1,a.2,p)

theorem resolution (z : RealFields T) (p : Bool) :
    project (raw (config T z) p) =
      ∑ a : Idx T, z (label a p) • atom (globalMode a) := by
  rw [Fintype.sum_prod_type]
  funext i j
  simp only [project_at,raw,config,Finset.sum_apply,Pi.smul_apply,label,globalMode,
    atom,polarized,project_at,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type]
  simp [unitA,ite_smul,mul_add,mul_ite,smul_add,smul_ite,Finset.sum_add_distrib]

def pairing (X : Vec R) : Tensor R →ₗ[ℝ] Tensor R →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q => avg (pair p (lie chart X q)))
    (fun p r q => by simp only [add_pair,map_add])
    (fun c p q => by
      simp only [pair,Pi.smul_apply,smul_mul_assoc,←Finset.smul_sum,map_smul])
    (fun p q r => by
      dsimp only
      rw [lie_eq,lie_eq,lie_eq,flow_add,act_add,add_act]
      simp only [pair_add,map_add]
      abel)
    (fun c p q => by
      have he : lie chart X (c • q) = c • lie chart X q := by
        funext i j
        simp only [lie,Pi.smul_apply,Derivation.map_smul,mul_smul_comm,smul_mul_assoc,
          smul_add,Finset.smul_sum]
      dsimp only
      rw [he]
      simp only [pair,Pi.smul_apply,mul_smul_comm,←Finset.smul_sum,map_smul])

theorem expands (X : Vec R) (z : RealFields T) :
    avg (val (config T z) (shift X)) =
      ∑ a : Idx T, ∑ b : Idx T,
        z (label a true) * (z (label b false) * transport X (globalMode a) (globalMode b)) := by
  rw [val_shift]
  change pairing X (project (raw (config T z) true)) (project (raw (config T z) false)) = _
  rw [resolution,resolution,map_sum (pairing X),LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul (pairing X),LinearMap.smul_apply,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_smul]
  rfl

def polynomial (X : Vec R) (T : Finset Frequency) : Input T :=
  ∑ a : Idx T, ∑ b : Idx T, (transport X (globalMode a) (globalMode b) : ℂ) •
    (MvPolynomial.X (label a true) * MvPolynomial.X (label b false))

theorem represents (X : Vec R) (T : Finset Frequency) : Represents X (polynomial X T) := by
  intro z
  rw [shiftData,expands]
  change MvPolynomial.aeval (R:=ℂ) (fun a => (z a:ℂ)) (polynomial X T) = _
  simp only [polynomial,map_sum,map_smul,map_mul,MvPolynomial.aeval_X,Complex.ofReal_sum,
    Complex.ofReal_mul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem reads {B : NormalForm} {X : Vec R} (hB : Encodes Cube.scale (shiftData X) B)
    (T : Finset Frequency) : Reads Cube.scale B (polynomial X T) := by
  obtain ⟨P,hP,h⟩ := hB T
  have he : P = polynomial X T :=
    real_ext fun z => (hP z).trans (represents X T z).symm
  rw [←he]
  exact h

#print axioms resolution
#print axioms pairing
#print axioms expands
#print axioms represents
#print axioms reads
end ADM.SplitWick.Domain.Spatial
