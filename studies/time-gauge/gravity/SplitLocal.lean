import SplitIncidence
import SplitStencilPoisson

/-! # Exact regulated brackets for local normal and shift densities -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick Finset
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι α κ A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

open TorusSpace
variable {x y : Site n} {k u p r : Form κ} {F : Family (Addr n κ) A}
    {K U D : Site n → Chart n κ}

/-- No coefficient expansion enters this condition. Each individual
monomial at x must be kinetic or a potential with unique off-center slots. -/
structure Normal (n : ℕ) (k u : Form κ) : Prop where
  kinetic : ∀ x, (expand n k x).On (central x)
  curvature : ∀ x, (expand n u x).On (Potential x)

def Shift (n : ℕ) (p : Form κ) := ∀ x, (expand n p x).On ApartPair

def lapse (k u : Form κ) (f : R) : Form κ := .mul (.coeff f) (.add k u)

theorem Exact.left_coeff {P Q : Chart n κ} (a : ℝ) (h : Exact F P Q) :
    Exact F ((Block.atom a []).prod P) Q := by
  have hv : ((Block.atom a []).prod P).wick F = (a:ℂ) • P.wick F := by
    simp [Block.wick,Block.atom,Block.prod,Finset.smul_sum,mul_smul]
  have hf : first F ((Block.atom a []).prod P) Q = (a:ℂ) • first F P Q := by
    simp [first,Block.atom,Block.prod,Finset.smul_sum,mul_assoc,smul_smul]
  rw [Exact,hv,hf,smul_mul_assoc,mul_smul_comm,← smul_sub,h]

theorem exact_grid (h : ∀ x y, Exact F (expand n p x) (expand n r y)) :
    Exact F (grid n p) (grid n r) := by
  apply Exact.scale
  apply exact_collect
  intro x _
  apply Exact.symm
  apply Exact.scale
  apply exact_collect
  exact fun y _ => (h x y).symm

variable [DecidableEq κ] {t : ℝ} (ht : F.C = Grid.C t)
include ht

theorem Normal.off (h : Normal n k u) (he : x ≠ y) :
    Exact F (expand n (.add k u) x) (expand n (.add k u) y) := by
  rw [expand,expand]
  exact ((exact_words (h.kinetic x) (h.kinetic y) (fun _ _ => centers ht he)).sum_right
    (exact_words (h.kinetic x) (h.curvature y) (fun _ _ => center_zone ht he))).plus
    ((exact_words (h.kinetic y) (h.curvature x) (fun _ _ => center_zone ht he.symm)).symm.sum_right
      (exact_words (h.curvature x) (h.curvature y) (fun _ _ hp hq => cold_cold ht hp.q hq.q)))

theorem Normal.hh (h : Normal n k u) (f g : R) :
    Exact F (grid n (lapse k u f)) (grid n (lapse k u g)) := by
  apply exact_grid
  intro x y
  simp only [lapse,expand]
  apply Exact.left_coeff
  apply Exact.symm
  apply Exact.left_coeff
  by_cases he : y = x
  · subst y
    exact exact_self _ _
  · exact h.off ht he

theorem Shift.dh (h : Shift n p) (hn : 20 ≤ n) (ho : Normal n k u) (f : R) :
    Exact F (grid n p) (grid n (lapse k u f)) := by
  apply exact_grid
  intro x y
  simp only [lapse,expand]
  apply Exact.symm
  apply Exact.left_coeff
  apply Exact.symm
  exact (exact_words (h x) (ho.kinetic y)
    (fun _ _ hp hq => pair_ball ht hn hp hq.inside)).sum_right
    (exact_words (h x) (ho.curvature y) (fun _ _ hp hq => pair_ball ht hn hp hq.region))

theorem Shift.dd (h : Shift n p) (g : Shift n r) :
    Exact F (grid n p) (grid n r) :=
  exact_grid fun x y => exact_words (h x) (g y) fun _ _ => pairs ht

#print axioms Exact.left_coeff
#print axioms exact_grid
#print axioms Normal.off
#print axioms Normal.hh
#print axioms Shift.dh
#print axioms Shift.dd

end ADM.Split
