import TorusLapseCancellation

/-! # Pointwise bounds for the reduced gauge pairing -/
noncomputable section
namespace ADM.Quantum.TorusLapse
open TorusSpace Filter
open LocalHessian (sine cosine)
open LatticeTT (Lattice freqSq tensor removed radial)
open LatticeLift (div_add tensor_trace tensor_div)
open LatticeChart
open LatticeGauge (strain strain_entry)
open LatticeAtlas (Free)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 930000
open LatticeGauge (parts strain_eq complete square normSq positive compare)
open Finset
variable {h Z : Tensor R}

def Cap (x : Point) (A : Tensor R) (m : ℝ) := ∀ i j, |eval x (A i j)| ≤ m

variable {x : Point} {A B : Tensor R} {m n : ℝ} {f : R} {X : Vec R}

theorem Cap.le (h : Cap x A m) (hm : m ≤ n) : Cap x A n := fun i j => (h i j).trans hm

theorem Cap.delta (x : Point) : Cap x (ADM.delta : Tensor R) 1 := by
  intro i j
  unfold ADM.delta
  split <;> simp

theorem Cap.transpose (h : Cap x A m) : Cap x (ADM.transpose A) m := fun i j => h j i

theorem Cap.plus (h : Cap x A m) (k : Cap x B n) : Cap x (A+B) (m+n) := by
  intro i j
  rw [Pi.add_apply,Pi.add_apply,map_add]
  exact (abs_add_le _ _).trans (add_le_add (h i j) (k i j))

theorem Cap.minus (h : Cap x A m) (k : Cap x B n) : Cap x (A-B) (m+n) := by
  intro i j
  rw [Pi.sub_apply,Pi.sub_apply,map_sub]
  exact (abs_sub _ _).trans (add_le_add (h i j) (k i j))

theorem cap_mul {u v : ℝ} (h : |u| ≤ m) (k : |v| ≤ n) : |u*v| ≤ m*n := by
  rw [abs_mul]
  exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

theorem Cap.by_scalar (h : Cap x A m) (k : |eval x f| ≤ n) : Cap x (f • A) (n*m) := by
  intro i j
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,map_mul]
  exact cap_mul k (h i j)

theorem cap_sum {g : I → ℝ} (h : ∀ i, |g i| ≤ m) : |∑ i, g i| ≤ 3*m := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  simp [I]

theorem Cap.contract (h : Cap x A m) (k : Cap x B n) : Cap x (act A B) (3*(m*n)) := by
  intro i j
  simp only [act,map_sum,map_mul]
  exact cap_sum fun l => cap_mul (h i l) (k l j)

theorem Cap.test (h : Cap x A m) (k : Cap x B n) : |eval x (pair A B)| ≤ 9*m*n := by
  simp only [pair,map_sum,map_mul]
  rw [show 9*m*n = 3*(3*(m*n)) by ring]
  exact cap_sum fun i => cap_sum fun j => cap_mul (h i j) (k i j)

theorem Cap.div (h : Cap x (JX X) m) : |eval x (chart.div X)| ≤ 3*m := by
  simp only [Electric.Chart.div,map_sum]
  exact cap_sum fun i => h i i

theorem flat_cap (hf : |eval x f| ≤ m) (hx : Cap x (JX X) m) : Cap x (flatGauge f X) (3*m) := by
  rw [flatGauge,strain_eq]
  exact (((Cap.delta x).by_scalar hf).plus (hx.plus hx.transpose)).le (le_of_eq (by ring))

theorem low_cap (hh : Cap x h n) (hz : Cap x Z n)
    (hf : |eval x f| ≤ m) (hx : Cap x (JX X) m) : Cap x (lowOrder h Z f X) (7*n*m) :=
  (((hz.by_scalar hf).plus (hx.contract hh)).plus (hh.contract hx.transpose)).le (le_of_eq (by ring))

theorem quadratic_cap (hx : Cap x (JX X) m) : Cap x (quadratic X) (6*m^2) :=
  ((hx.contract hx).minus (hx.by_scalar hx.div)).le (le_of_eq (by ring))

/-- Local control of the lapse and the gradient of the shift. -/
def density (f : R) (X : Vec R) : R := f^2 + pair (JX X) (JX X)

theorem density_bounds (x : Point) (f : R) (X : Vec R) :
    ∃ m : ℝ, m^2 = eval x (density f X) ∧ |eval x f| ≤ m ∧ Cap x (JX X) m := by
  let A := JX X
  have he : eval x (density f X) = eval x f ^ 2 + ∑ i, ∑ j, eval x (A i j) ^ 2 := by
    simp only [density,pair,map_add,map_sum,map_mul,sq]; rfl
  have h₀ : 0 ≤ ∑ i, ∑ j, eval x (A i j) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [he]
  have hn := add_nonneg (sq_nonneg (eval x f)) h₀
  refine ⟨_,Real.sq_sqrt hn,?_,?_⟩
  · exact (le_of_sq_le_sq (by rw [sq_abs,Real.sq_sqrt hn]; exact le_add_of_nonneg_right h₀)
      (Real.sqrt_nonneg _))
  · intro i j
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs,Real.sq_sqrt hn]
    refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
    exact (single_le_sum (f := fun k => eval x (A i k)^2) (fun _ _ => sq_nonneg _)
      (mem_univ j)).trans (single_le_sum (f := fun l => ∑ k, eval x (A l k)^2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))

theorem density_bound (hh : Cap x h n) (hz : Cap x Z n) (f : R) (X : Vec R) :
    |eval x (pair (flatGauge f X) (lowOrder h Z f X) + 2 * pair h (quadratic X))| ≤
      297*n * eval x (density f X) := by
  obtain ⟨m,hm,hf,hx⟩ := density_bounds x f X
  rw [map_add,map_mul,map_ofNat,← hm]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine (add_le_add ((flat_cap hf hx).test (low_cap hh hz hf hx))
    (mul_le_mul_of_nonneg_left (hh.test (quadratic_cap hx)) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  exact le_of_eq (by ring)

#print axioms density_bound
end ADM.Quantum.TorusLapse
