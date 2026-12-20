import Formal.ClockAbstainDevice

/-!
Each ordered pair of basis labels supplies two numbers
from a detector. Use its mean diagonal and its complex
off-diagonal entry. Repeated labels count once and get
a zero cross term.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Abstain
open Readout Resonance Register Offset Apparatus Grouped

open ExchangeRead BinaryStates BinarySign EnergyShell Selection Witness Real
open Frozen (pop)
open scoped ComplexConjugate
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {T : Operator Z} {U : Bool → Operator Z}
variable {M : Operator (Z × Z)} {V : Bool → Operator (Z × Z)} {x y : Z × Z}

def centre (T : Operator Z) (i j : Z) := ((mat T i i).re + (mat T j j).re)/2
def edge (T : Operator Z) (i j : Z) := if i=j then 0 else mat T i j

theorem cell (T : Operator Z) (i j : Z) : mat T i j = dot (Meter.ket i) (T (Meter.ket j)) := by
  rw [mat,LinearMap.toMatrix'_apply]
  have c : (fun z => if z = j then (1:ℂ) else 0) = Meter.ket j := by
    funext z;simp [Meter.ket,eq_comm]
  rw [c]
  simp [dot,Meter.ket]

theorem herm (g : Effect T) (i j : Z) : mat T j i = conj (mat T i j) := by
  rw [cell,cell,dual,g.herm]

theorem diagonal (g : Effect T) (i : Z) : (mat T i i).re ∈ Set.Icc (0:ℝ) 1 := by
  rw [cell]
  exact ⟨g.lower _,(g.upper _).trans_eq (Quadrature.dirac i)⟩

theorem interval (g : Effect T) (i j : Z) : centre T i j ∈ Set.Icc (0:ℝ) 1 := by
  have d := diagonal g i
  have e := diagonal g j
  rw [centre]
  constructor <;> linarith [d.1,d.2,e.1,e.2]

theorem sum_entries (T U : Operator Z) (i j : Z) :
    centre (T+U) i j = centre T i j + centre U i j ∧
    edge (T+U) i j = edge T i j + edge U i j := by
  constructor
  · simp only [centre,mat,map_add,Matrix.add_apply,Complex.add_re];ring
  by_cases g : i=j <;> simp [edge,g,mat]

theorem other (T : Operator Z) (i j : Z) :
    centre (1-T) i j = 1-centre T i j ∧ edge (1-T) i j = -edge T i j := by
  constructor
  · simp only [centre,mat,map_sub,LinearMap.toMatrix'_one,Matrix.sub_apply,
      Matrix.one_apply_eq,Complex.sub_re,Complex.one_re];ring
  by_cases g : i=j <;> simp [edge,g,mat]

theorem phase_probe (g : Effect T) (i j : Z) {u : ℂ} (a : ‖u‖ = 1) :
    0 ≤ centre T i j + (edge T i j * u).re := by
  by_cases e : i=j
  · rw [edge,if_pos e,zero_mul,Complex.zero_re,add_zero]
    exact (interval g i j).1
  have dot_add_l : ∀ x y z : Z → ℂ, dot (x+y) z = dot x z + dot y z := by
    intro x y z;simp [dot,add_mul,sum_add_distrib]
  have r := g.lower (Meter.ket i + u • Meter.ket j)
  simp only [mean,map_add,map_smul,dot_add_l,dot_add_r,dot_scale_l,dot_scale_r,
    ← cell] at r
  rw [herm g i j,← mul_assoc u (conj u),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,a,one_pow,Complex.ofReal_one,one_mul,
    ← map_mul,Complex.add_re,Complex.add_re,Complex.add_re,Complex.conj_re] at r
  rw [centre,edge,if_neg e,mul_comm (mat T i j)]
  linarith

theorem bound (g : Effect T) (i j : Z) : ‖edge T i j‖ ≤ centre T i j := by
  let z := edge T i j
  by_cases p : z = 0
  · change ‖z‖ ≤ _;rw [p,norm_zero];exact (interval g i j).1
  have n : 0 < ‖z‖ := norm_pos_iff.mpr p
  have a : ‖-conj z / (‖z‖:ℂ)‖ = 1 := by
    simp [div_self n.ne']
  have e := phase_probe g i j a
  change 0 ≤ centre T i j + (z * (-conj z / (‖z‖:ℂ))).re at e
  have k : z * (-conj z / (‖z‖:ℂ)) = -(‖z‖:ℂ) := by
    rw [← mul_div_assoc,mul_neg,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
    have m := Complex.ofReal_ne_zero.mpr n.ne'
    field_simp
  rw [k,Complex.neg_re,Complex.ofReal_re] at e
  change ‖z‖ ≤ _
  linarith

end ClockNetwork.Abstain
