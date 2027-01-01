import SplitLongClock
import SplitNodalWick

/-! # The area rate and the actual divided commutator in the displaced vacuum -/
noncomputable section
namespace ADM.Split.AxialLie
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
open Dispersion (Axial Nonalias cosMode sinMode cosProfile)
open NodeShift (spatial DS)
open Three.BetaTest (movedSite)
variable {n : ℕ} {z : Raw n} {u v : R}

open AxialData
variable {k : ℤ} {a b : Cell n → ℝ} {p t : ℝ}

variable {d : ℝ}

def vacuumTests (z : Raw n) (d : ℝ) : Prop :=
  (∀ f, Grid.gram 1 (Semi.raw [C f] d z 1) = 0) ∧
  (∀ f, Grid.gram 1 (Semi.raw [Laplace.CE f] d z 1) = 0) ∧
  (∀ X, Grid.gram 1 (Semi.raw [DS X] d z 1) = 0)

theorem vacuum_iff (z : Raw n) (d : ℝ) : vacuumTests z d ↔ OnGrid z := by
  simp only [vacuumTests, OnGrid, C, Laplace.CE, DS, NodalWick.leaf, eval_grid, Complex.ofReal_eq_zero]

def divided (z : Raw n) (d : ℝ) (k : ℤ) (δ : ℝ) : ℂ :=
  Grid.gram 1 (Semi.Test.D d (Semi.raw [DS (cosineShift k δ)] d z)
    (Semi.raw [DS (sineShift k δ)] d z) 1)

theorem divided_clock (hz : Flat z) (hd : d ≠ 0) (X : Vec R) (k : ℤ) (δ : ℝ) :
    divided z d k δ = ((-clock z X * factor n k : ℝ) : ℂ) := by
  rw [divided, NodalWick.dd_commutator z hd, ← identity hz X k δ]
  rfl

theorem divided_data (hd : d ≠ 0) (p : ℝ) (a b : Cell n → ℝ) (t : ℝ) (k : ℤ) (δ : ℝ) :
    divided (data p a b t) d k δ = ((t * p * factor n k : ℝ) : ℂ) := by
  rw [divided,NodalWick.dd_commutator _ hd,←data_anomaly p a b t k δ]
  rfl

/-- All single constraints have zero mean, yet a pair cannot both annihilate this vector. -/
theorem vacuum_obstruction (hp : p ≠ 0) (ht : t ≠ 0) (ha : Axial a) (hb : Axial b)
    (hk : Nonalias n k) (hn : Odd (n+1)) (hd : d ≠ 0) (δ : ℝ) :
    vacuumTests (data p a b t) d ∧ (∀ X, clock (data p a b t) X ≠ 0) ∧
    divided (data p a b t) d k δ ≠ 0 ∧
    ¬ (Semi.raw [DS (cosineShift k δ)] d (data p a b t) 1 = 0 ∧
       Semi.raw [DS (sineShift k δ)] d (data p a b t) 1 = 0) := by
  obtain ⟨he,hr,hc⟩ := on_shell hp ht ha hb hk hn δ
  have h : divided (data p a b t) d k δ ≠ 0 := by
    rw [divided,NodalWick.dd_commutator _ hd, Ne, Complex.ofReal_eq_zero]
    exact hc
  refine ⟨(vacuum_iff _ _).mpr he,hr,h,?_⟩
  rintro ⟨hx,hy⟩
  apply h
  simp [divided,Semi.Test.D,Module.End.mul_apply,hx,hy]

#print axioms vacuum_iff
#print axioms divided_clock
#print axioms divided_data
#print axioms vacuum_obstruction

end ADM.Split.AxialLie
