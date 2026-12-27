import Formal.ClockMixedReferenceOccupied

/-!
All occupied directions form an orthonormal family. Their coefficient
vector alone suffices as the state of the smaller reference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.MixedReference
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexOrder MatrixOrder Kronecker
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {H P : Operator X} {K : Operator Y} {E : I → ℝ}

variable (r : Reference Y) (B : Bands r.law E)

def inject : Offset.Map (Live r B) Y where
  toFun := Register.expand (direction r B)
  map_add' u v := funext fun x => by simp [expand,add_mul,sum_add_distrib]
  map_smul' a u := funext fun x => by simp [expand,mul_sum,mul_assoc]

theorem norm (u : Live r B → ℂ) : weight (inject r B u) = weight u := by
  apply Complex.ofReal_injective
  rw [← dot_self,← dot_self]
  exact (family r B).coordinates u u

theorem recover : inject r B (coefficient r B) = r.state := by
  change Register.expand _ _ = _
  rw [expand_eq]
  refine Eq.trans ?_ (B.total r.state)
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
    _ (restores r B)
  intro i h
  by_contra g
  exact h ⟨⟨i,g⟩,rfl⟩

def small : Reference (Live r B) where
  law := Monitor.paint (fun i => E i.val)
  herm := Monitor.paint_sym _
  state := coefficient r B
  normalized := by rw [← norm r B,recover,r.normalized]

def copy : Compressed.Copy (small r B) r where
  map := inject r B
  iso := norm r B
  state := recover r B
  intertwine u := by
    change Register.expand _ (Monitor.paint _ u) = r.law (Register.expand _ _)
    rw [expand_eq,expand_eq,map_sum]
    apply sum_congr rfl
    intro i _
    rw [Monitor.paint_at,map_smul,mode,mul_smul,smul_comm]

theorem levels : Fintype.card (Live r B) ≤ Fintype.card I :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

theorem small_mass (i : Live r B) :
    Complex.normSq ((small r B).state i) = weight (B.part i.val r.state) := by
  change Complex.normSq ((Real.sqrt _ : ℝ) : ℂ) = _
  rw [Complex.normSq_ofReal,← sq,Real.sq_sqrt (weight_nn _)]

end ClockNetwork.MixedReference
