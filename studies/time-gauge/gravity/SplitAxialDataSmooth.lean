import SplitAxialDataTensor
import SplitLaplaceContinuum

/-! Smooth torus profiles, their exact samples and continuum fields. -/
noncomputable section
namespace ADM.Split.AxialData
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}

/-- Smooth transverse trace. The only division uses the real constant `p`. -/
def smoothTrace (p : ℝ) (a b : R) : R :=
  algebraMap ℝ R (p / 2) + algebraMap ℝ R (2 / p) * (a ^ 2 + b ^ 2)

def smoothGeneral (p : ℝ) (v a b : R) (t : ℝ) : Data := fun z =>
  if z.2 then algebraMap ℝ R t * tensor (algebraMap ℝ R p) v a b z.1.1 z.1.2
  else delta z.1.1 z.1.2

def smooth (p : ℝ) (a b : R) (t : ℝ) : Data := smoothGeneral p (smoothTrace p a b) a b t

theorem eval_smoothTrace (p : ℝ) (a b : R) (x : Point) :
    eval x (smoothTrace p a b) = solve p (eval x a) (eval x b) := by
  simp only [smoothTrace, solve, map_add, map_mul, map_pow, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem eval_tensor (p v a b : R) (x : Point) (i j : I) :
    eval x (tensor p v a b i j) = tensor (eval x p) (eval x v) (eval x a) (eval x b) i j := by
  have h : eval x (half R) = half ℝ := rfl
  fin_cases i <;> fin_cases j <;> simp [tensor, h]

theorem restrict_smoothGeneral (n : ℕ) (p : ℝ) (v a b : R) (t : ℝ) :
    restrict n (smoothGeneral p v a b t) =
      general p (sample n v) (sample n a) (sample n b) t := by
  funext z
  rcases z with ⟨x, ⟨i, j⟩, w⟩
  cases w
  · by_cases h : i = j <;> simp [SplitLimit.restrict, sample, smoothGeneral, general, delta, h]
  · simp only [SplitLimit.restrict, sample, smoothGeneral, general, ↓reduceIte, map_mul, eval_tensor]
    rfl

theorem restrict_smooth (n : ℕ) (p : ℝ) (a b : R) (t : ℝ) :
    restrict n (smooth p a b t) = data p (sample n a) (sample n b) t := by
  have h : sample n (smoothTrace p a b) = transverse p (sample n a) (sample n b) :=
    funext fun x => eval_smoothTrace p a b (node n x)
  rw [smooth, restrict_smoothGeneral, h, data]

theorem metric_smoothGeneral (p : ℝ) (v a b : R) (t : ℝ) :
    metric (smoothGeneral p v a b t) = delta :=
  project_eq delta_sym

theorem momentum_smoothGeneral (p : ℝ) (v a b : R) (t : ℝ) :
    momentum (smoothGeneral p v a b t) =
      algebraMap ℝ R t • tensor (algebraMap ℝ R p) v a b := by
  refine project_eq (M := algebraMap ℝ R t • tensor (algebraMap ℝ R p) v a b) ?_
  intro i j
  simp only [Pi.smul_apply, tensor_sym (algebraMap ℝ R p) v a b j i]

theorem metric_smooth (p : ℝ) (a b : R) (t : ℝ) : metric (smooth p a b t) = delta :=
  metric_smoothGeneral p _ a b t

theorem momentum_smooth (p : ℝ) (a b : R) (t : ℝ) :
    momentum (smooth p a b t) =
      algebraMap ℝ R t • tensor (algebraMap ℝ R p) (smoothTrace p a b) a b :=
  momentum_smoothGeneral p _ a b t

#print axioms eval_smoothTrace
#print axioms eval_tensor
#print axioms restrict_smoothGeneral
#print axioms restrict_smooth
#print axioms metric_smoothGeneral
#print axioms momentum_smoothGeneral
#print axioms metric_smooth
#print axioms momentum_smooth

end ADM.Split.AxialData
