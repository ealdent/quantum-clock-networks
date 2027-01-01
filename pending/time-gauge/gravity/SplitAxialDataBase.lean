import SplitLaplaceBase

/-! Exact axial momenta over the flat three-torus metric. -/
noncomputable section
namespace ADM.Split.AxialData
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}

section Algebra
variable {S : Type} [CommRing S] [Algebra ℝ S]

/-- The transverse trace is `v`. The two polarization entries are `a` and `b`. -/
def tensor (p v a b : S) : Tensor S :=
  ![![p, 0, 0], ![0, half S * v + a, b], ![0, b, half S * v - a]]

theorem tensor_sym (p v a b : S) : Sym (tensor p v a b) := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

end Algebra

def solve (p a b : ℝ) : ℝ := p / 2 + 2 * (a ^ 2 + b ^ 2) / p

def transverse (p : ℝ) (a b : Cell n → ℝ) (x : Cell n) : ℝ :=
  solve p (a x) (b x)

/-- Free transverse trace and a common real scale for every momentum entry. -/
def general (p : ℝ) (v a b : Cell n → ℝ) (t : ℝ) : Raw n := fun z =>
  if z.2.2 then t * tensor p (v z.1) (a z.1) (b z.1) z.2.1.1 z.2.1.2
  else delta z.2.1.1 z.2.1.2

def data (p : ℝ) (a b : Cell n → ℝ) (t : ℝ) : Raw n :=
  general p (transverse p a b) a b t

theorem data_zero (p : ℝ) (a b : Cell n → ℝ) : data p a b 0 = diagStep n := by
  funext z
  simp only [data, general, zero_mul, diagStep]

theorem momentumAt_general (p : ℝ) (v a b : Cell n → ℝ) (t : ℝ) (x : Cell n) :
    momentumAt (general p v a b t) x = t • tensor p (v x) (a x) (b x) := by
  funext i j
  simp only [momentumAt, general, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
  rw [tensor_sym p (v x) (a x) (b x) j i]
  ring

theorem momentumAt_data (p : ℝ) (a b : Cell n → ℝ) (t : ℝ) (x : Cell n) :
    momentumAt (data p a b t) x = t • tensor p (transverse p a b x) (a x) (b x) :=
  momentumAt_general p _ a b t x

#print axioms tensor_sym
#print axioms data_zero
#print axioms momentumAt_general
#print axioms momentumAt_data

end ADM.Split.AxialData
