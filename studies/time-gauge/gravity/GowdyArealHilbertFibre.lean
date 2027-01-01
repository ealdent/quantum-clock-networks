import GowdyArealHilbertWaves
import GowdyArealHilbertPair
import GowdyArealMass

/-! # Unitary coupled dynamics at each positive value of the scale -/
noncomputable section
namespace ADM.Gowdy.ArealHilbert
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory
open Weyl (Time)
open Physical (fixed Sector)
open Real
open scoped InnerProductSpace

variable (e : Sign)

open ArealFree
open ArealMass (M)

/-- Positive geometric scale L = exp l and physical areas exp a, exp b. -/
def shear (l a b : ℝ) := e.val * (b-a) / M (exp l)

theorem mass_pos (l : ℝ) : 0 < M (exp l) := by unfold M; positivity

theorem canonical_time (l a b : ℝ) :
    shear e l a b = ArealMass.elapsed e.val (exp l) (time l a).val (time l b).val := by
  rw [time_val,time_val,ArealMass.elapsed_area e.val (exp_pos _),ArealMass.elapsed,
    log_div (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp]
  rfl

theorem shear_comp (l a b c : ℝ) :
    shear e l a c = shear e l b c + shear e l a b := by unfold shear; ring

theorem shear_rev (l a b : ℝ) : shear e l b a = -shear e l a b := by unfold shear; ring

abbrev Fibre := Kin fixed

def unitary (l a b : ℝ) : Op Fibre :=
  pair (waves e (time l a) (time l b)) (shear e l a b)

theorem apply_fibre (l a b : ℝ) (x : Fibre) :
    unitary e l a b x = U (shear e l a b) (lift (waves e (time l a) (time l b)) x) := rfl

theorem fibre_ae (l a b : ℝ) (x : Fibre) :
    ⇑(unitary e l a b x) =ᵐ[volume] fun p =>
      Weyl.phase (-(shear e l a b * p^2/2)) • waves e (time l a) (time l b) (x p) := by
  rw [apply_fibre]
  refine (U_ae _ _).trans ?_
  filter_upwards [lift_ae (waves e (time l a) (time l b)) x] with p hp
  rw [hp]

theorem self (l a : ℝ) (x : Fibre) : unitary e l a a x = x :=
  pair_self (waves_self e (time l a)) (show shear e l a a = 0 by simp [shear]) x

theorem comp (l a b c : ℝ) (x : Fibre) :
    unitary e l b c (unitary e l a b x) = unitary e l a c x :=
  pair_comp (waves_comp e (time l a) (time l b) (time l c)) (shear_comp e l a b c) x

theorem wave_joint : Continuous (fun z : ℝ × ℝ × ℝ × fixed =>
    waves e (time z.1 z.2.1) (time z.1 z.2.2.1) z.2.2.2) := by
  have ha : Continuous (fun z : ℝ × ℝ × ℝ × fixed => time z.1 z.2.1) :=
    areaAt_continuous.comp (show Continuous (fun z : ℝ × ℝ × ℝ × fixed =>
      z.2.1 - z.1) by fun_prop)
  have hb : Continuous (fun z : ℝ × ℝ × ℝ × fixed => time z.1 z.2.2.1) :=
    areaAt_continuous.comp (show Continuous (fun z : ℝ × ℝ × ℝ × fixed =>
      z.2.2.1 - z.1) by fun_prop)
  have hx : Continuous (fun z : ℝ × ℝ × ℝ × fixed => z.2.2.2) := by fun_prop
  have h := (waves_joint e).comp (ha.prodMk (hb.prodMk hx))
  exact h

theorem shear_joint : Continuous (fun z : ℝ × ℝ × ℝ => shear e z.1 z.2.1 z.2.2) := by
  apply Continuous.div
  · fun_prop
  · unfold M
    fun_prop
  · exact fun z => (mass_pos z.1).ne'

theorem joint : Continuous (fun z : ℝ × ℝ × ℝ × Fibre =>
    unitary e z.1 z.2.1 z.2.2.1 z.2.2.2) :=
  pair_joint (fun l a b => waves e (time l a) (time l b)) (shear e)
    (wave_joint e) (shear_joint e)

#print axioms mass_pos
#print axioms canonical_time
#print axioms shear_comp
#print axioms shear_rev
#print axioms apply_fibre
#print axioms fibre_ae
#print axioms self
#print axioms comp
#print axioms wave_joint
#print axioms shear_joint
#print axioms joint

end ADM.Gowdy.ArealHilbert
