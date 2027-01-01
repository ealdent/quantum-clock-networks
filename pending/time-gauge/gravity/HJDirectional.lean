import HJWaveJets
import HJPointwise

/-! # Ordered derivatives of the original complex waves

All derivative tests below use actual real scalar derivatives along
the existing configuration curves. The intermediate derivatives are
again waves in the polynomial domain.
-/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 900000

def directional (w : Fields J) : Module.End ℂ Wave :=
  (region.shift (region.formLine w)).preserve.op

theorem directional_deriv (w : Fields J) (p : Wave) (z : Q) :
    HasDerivAt (fun t => p.val (line z w t)) ((directional w p).val z) 0 := by
  obtain ⟨p,r,rfl⟩ := Domain.cases _ p
  let s := region.shift (region.formLine w)
  have d (a : Poly L) :
      HasDerivAt (fun t => Poly.ev (region.calculus.value (line z w t)) a)
        (Poly.ev (region.calculus.value z) (Poly.delta s.S a)) 0 := by
    rw [region.calculus.delta_value z s.S w (s.value z)]
    exact region.calculus.first z w a
  rw [directional, Domain.Preserves.op_wave]
  exact (d p).ofReal_comp.add ((d r).ofReal_comp.const_mul Complex.I)

theorem directional_eq (w : Fields J) (p : Wave) :
    (directional w p).val = firstAt p.val w :=
  funext fun z => (directional_deriv w p z).deriv.symm

theorem directional_mult (w : Fields J) (a : L) (p : Wave) :
    directional w (mult a p) =
      mult (region.linearChange w a) p + mult a (directional w p) := by
  apply Subtype.ext
  funext z
  have h := directional_deriv w (mult a p) z
  simp only [mult_apply] at h
  have r := ((region.jet z a w).base.average.ofReal_comp).mul (directional_deriv w p z)
  rw [line_zero, Region.start] at r
  rw [Submodule.coe_add, Pi.add_apply, mult_apply, mult_apply]
  change _ = (avg (region.read z (region.linearChange w a)) : ℂ) * p.val z + _
  rw [Region.read_change]
  exact h.unique r

theorem change_weight (w : Fields J) (r : R) (a : L) :
    mult (region.linearChange w (region.constant r * a)) =
      mult (region.constant r * region.linearChange w a) := by
  apply mult_eq
  apply (ofLabel_eq _ _).mpr
  intro z
  change avg (region.read z _) = avg (region.read z _)
  rw [Region.read_change, Region.velocity_mul, Region.velocity_const, zero_mul, zero_add,
    map_mul (region.read z), Region.read_change]

/-- The head of the list is the outermost derivative. -/
def jet (p : Wave) : List (Fields J) → Wave
  | [] => p
  | w :: ws => directional w (jet p ws)

theorem jet_nil (p : Wave) : jet p [] = p := rfl

theorem jet_deriv (p : Wave) (w : Fields J) (ws : List (Fields J)) (z : Q) :
    HasDerivAt (fun t => (jet p ws).val (line z w t)) ((jet p (w::ws)).val z) 0 :=
  directional_deriv w (jet p ws) z

theorem jet_firstAt (p : Wave) (w : Fields J) (ws : List (Fields J)) :
    (jet p (w::ws)).val = firstAt (jet p ws).val w := directional_eq w _

/-- Direct iteration of the ordinary derivative, on scalar functions. -/
def iterated (f : Q → ℂ) : List (Fields J) → Q → ℂ
  | [] => f
  | w :: ws => firstAt (iterated f ws) w

theorem jet_eq_iterated (p : Wave) (ws : List (Fields J)) :
    (jet p ws).val = iterated p.val ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [jet_firstAt, iterated, ih]

theorem iterated_deriv (p : Wave) (w : Fields J) (ws : List (Fields J)) (z : Q) :
    HasDerivAt (fun t => iterated p.val ws (line z w t)) (iterated p.val (w::ws) z) 0 := by
  simp only [← jet_eq_iterated]
  exact jet_deriv _ _ _ _

theorem jet_zero (ws : List (Fields J)) : jet 0 ws = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [jet, ih, map_zero]

#print axioms directional_deriv
#print axioms directional_mult
#print axioms change_weight
#print axioms jet_deriv
#print axioms jet_eq_iterated
#print axioms iterated_deriv
end ADM.Quantum.HJ.Oscillation
