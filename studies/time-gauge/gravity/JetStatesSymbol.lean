import JetStatesFlat
import JetStatesSeparate
import JetWardPhysical
import HalfFockDerivative

/-!
# The full cylinder-polynomial quotient without a reference potential

Each cyclic vector has a unique polynomial readout on the actual scalar
gradient probes. It intertwines the three classes of constraints.
-/
noncomputable section
namespace ADM.Quantum.JetStates
open TorusSpace hiding field
open JetWard HalfFock
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 245000
set_option maxHeartbeats 1180000

variable {u : Interaction} {Λ : ℝ}

def Reads (p : Cyclic u Λ) (q : P) : Prop :=
  ∀ a, sample u Λ (flat a) p = q.val (gradientEnergy a)

namespace Reads
variable {p p' : Cyclic u Λ} {q q' : P}

theorem unique (h : Reads p q) (k : Reads p q') : q = q' :=
  energy_ext fun f => (h f).symm.trans (k f)

theorem unit (u : Interaction) (Λ : ℝ) : Reads (cyclicUnit u Λ) 1 :=
  fun _ => sample_unit _ _ _

theorem add (h : Reads p q) (k : Reads p' q') : Reads (p+p') (q+q') := by
  intro a
  rw [map_add,h a,k a]
  rfl

theorem smul (h : Reads p q) (c : ℂ) : Reads (c • p) (c • q) := by
  intro a
  rw [map_smul,h a]
  rfl

theorem normal (h : Reads p q) (f : R) : Reads (Hcyc u Λ f p) (field f * q) := by
  intro a
  rw [sample_normal,subleading_flat,h a]
  rfl

end Reads

theorem read_exists (p : Cyclic u Λ) : ∃ q, Reads p q := by
  induction p using cyclic_induction u Λ with
  | h0 => exact ⟨0,fun _ => map_zero _⟩
  | hadd p q ih ik => exact ⟨_,ih.choose_spec.add ik.choose_spec⟩
  | hsmul c p ih => exact ⟨_,ih.choose_spec.smul c⟩
  | hword xs =>
    induction xs with
    | nil => exact ⟨_,Reads.unit _ _⟩
    | cons f fs ih => exact ⟨_,ih.choose_spec.normal f⟩

variable (u Λ)

def symbol : Cyclic u Λ →ₗ[ℂ] P where
  toFun p := (read_exists p).choose
  map_add' p q := Reads.unique (read_exists _).choose_spec
    ((read_exists p).choose_spec.add (read_exists q).choose_spec)
  map_smul' c p := Reads.unique (read_exists _).choose_spec ((read_exists p).choose_spec.smul c)

theorem symbol_reads (p : Cyclic u Λ) : Reads p (symbol u Λ p) := (read_exists p).choose_spec

theorem symbol_unit : symbol u Λ (cyclicUnit u Λ) = 1 :=
  (symbol_reads u Λ _).unique (Reads.unit _ _)

theorem symbol_normal (f : R) (p : Cyclic u Λ) :
    symbol u Λ (Hcyc u Λ f p) = field f * symbol u Λ p :=
  (symbol_reads u Λ _).unique ((symbol_reads u Λ p).normal f)

theorem symbol_onto : Function.Surjective (symbol u Λ) := by
  intro p
  induction p using polys_induction with
  | constant c =>
    refine ⟨c • cyclicUnit u Λ,?_⟩
    rw [map_smul,symbol_unit,← lit_mul,mul_one]
  | add p q ih ik =>
    obtain ⟨a,rfl⟩ := ih
    obtain ⟨b,rfl⟩ := ik
    exact ⟨a+b,map_add _ _ _⟩
  | step f p ih =>
    obtain ⟨a,rfl⟩ := ih
    exact ⟨_,symbol_normal u Λ f a⟩

theorem symbol_spatial (X : Vec R) (p : Cyclic u Λ) :
    symbol u Λ (Dcyc u Λ X p) = HalfFock.D X (symbol u Λ p) := by
  induction p using cyclic_induction u Λ with
  | h0 => rw [map_zero,map_zero,map_zero]
  | hadd p q ih ik => rw [map_add,map_add,ih,ik,map_add,map_add]
  | hsmul c p ih => rw [map_smul,map_smul,ih,map_smul,map_smul]
  | hword xs =>
    induction xs with
    | nil =>
      have e : Dcyc u Λ X (cyclicUnit u Λ) = 0 := Subtype.ext (HJ.D_seed X)
      rw [cyclicWord_nil,e,map_zero,symbol_unit,D_one]
    | cons f fs ih =>
      let q := cyclicWord u Λ fs
      have e : Dcyc u Λ X (Hcyc u Λ f q) =
          Complex.I • Hcyc u Λ (HalfFock.transport X f) q + Hcyc u Λ f (Dcyc u Λ X q) := by
        apply Subtype.ext
        have r := LinearMap.congr_fun (Half.half_DH u Λ f X) q.val
        rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
          LinearMap.smul_apply,sub_eq_iff_eq_add] at r
        exact r
      rw [cyclicWord_cons,e,map_add,map_smul,symbol_normal,symbol_normal,symbol_normal,
        D_mul,D_field,smul_mul_assoc,ih]

theorem symbol_structure (N M : R) (p : Cyclic u Λ) : symbol u Λ (Scyc u Λ N M p) = 0 := by
  have e : Scyc u Λ N M p = (-Complex.I) •
      (Hcyc u Λ N (Hcyc u Λ M p) - Hcyc u Λ M (Hcyc u Λ N p)) :=
    Subtype.ext (structure_eq u Λ N M p.val)
  rw [e,map_smul,map_sub (symbol u Λ) (Hcyc u Λ N (Hcyc u Λ M p))
    (Hcyc u Λ M (Hcyc u Λ N p)),symbol_normal,symbol_normal,symbol_normal,symbol_normal,
    mul_left_comm (field N),sub_self,smul_zero]

#print axioms symbol_reads
#print axioms symbol_unit
#print axioms symbol_normal
#print axioms symbol_onto
#print axioms symbol_spatial
#print axioms symbol_structure
end ADM.Quantum.JetStates
