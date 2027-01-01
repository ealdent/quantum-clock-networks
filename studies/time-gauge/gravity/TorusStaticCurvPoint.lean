import TorusStaticCurvBase

/-! # Entrywise estimates for the two connection slots

The common bound on all first derivatives is the square root of their
pointwise sum of squares. This choice also covers points where it vanishes. -/
noncomputable section
namespace ADM.Quantum.TorusStaticCurv
open TorusSpace Filter Finset
open scoped Topology
open EinsteinVertex (gradient raised)
open LatticeReduced (connectionLinear)
open TorusLapse (Cap)
open LatticeAtlas (Free)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 900000

open TorusLapse (cap_mul cap_sum)

def ConnCap (x : Point) (C : Connection R) (m : ℝ) : Prop := ∀ k, Cap x (C k) m

variable {x : Point} {X A : Tensor R} {U V : Connection R} {m n a : ℝ}

theorem grad_bound (x : Point) (X : Tensor R) :
    ∃ m : ℝ, 0 ≤ m ∧ m^2 = eval x (gradSq X) ∧ ConnCap x (gradient X) m := by
  let F := fun k i j => eval x (chart.d k (X i j)) ^ 2
  have h1 (k i : I) : 0 ≤ ∑ j, F k i j := sum_nonneg fun _ _ => sq_nonneg _
  have h2 (k : I) : 0 ≤ ∑ i, ∑ j, F k i j := sum_nonneg fun i _ => h1 k i
  have h3 : 0 ≤ ∑ k, ∑ i, ∑ j, F k i j := sum_nonneg fun k _ => h2 k
  have e : eval x (gradSq X) = ∑ k, ∑ i, ∑ j, F k i j := by
    simp only [gradSq,pair,dT,map_sum,map_mul,F,sq]
  rw [e]
  refine ⟨_,Real.sqrt_nonneg _,Real.sq_sqrt h3,?_⟩
  intro k i j
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs,Real.sq_sqrt h3]
  exact ((single_le_sum (f := F k i) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
    (single_le_sum (f := fun l => ∑ u, F k l u) (fun l _ => h1 k l) (mem_univ i))).trans
    (single_le_sum (f := fun r => ∑ l, ∑ u, F r l u) (fun r _ => h2 r) (mem_univ k))

theorem linear_cap (h : ConnCap x (gradient X) m) :
    ConnCap x (connectionLinear X) (3/2*m) := by
  intro k i j
  simp only [connectionLinear,EinsteinVertex.first,map_mul,map_add,map_sub,
    show eval x (half R) = 1/2 from rfl]
  have h₁ := (abs_add_le _ _).trans (add_le_add (h i k j) (h j k i))
  have h₂ := (abs_sub _ _).trans (add_le_add h₁ (h k i j))
  refine (cap_mul (le_refl |(1/2:ℝ)|) h₂).trans ?_
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact le_of_eq (by ring)

theorem raised_cap (ha : Cap x A a) (hu : ConnCap x U m) :
    ConnCap x (raised A U) (3*(a*m)) := by
  intro k i j
  simp only [raised,map_sum,map_mul]
  exact cap_sum fun l => cap_mul (ha k l) (hu l i j)

theorem raised_split (B : Tensor R) (C : Connection R) :
    raised B C = raised (B-delta) C + C := by
  have h := EinsteinVertex.raised_add₁ (B-delta) delta C
  rwa [sub_add_cancel,EinsteinVertex.raised_delta] at h

theorem raised_near (ha : Cap x (A-delta) a) (hu : ConnCap x U (3/2*m))
    (hm : 0 ≤ m) (hs : a ≤ 1/9) :
    ConnCap x (raised A U) (2*m) := by
  rw [raised_split]
  intro k
  exact (((raised_cap ha hu) k).plus (hu k)).le (by nlinarith)

theorem contract_cap (ha : Cap x A a) (hu : ConnCap x U m) (hv : ConnCap x V n) :
    |eval x (EinsteinVertex.contract A U V)| ≤ 162*a*m*n := by
  simp only [EinsteinVertex.contract_eq,map_sum,map_mul,map_sub]
  rw [show 162*a*m*n = 3*(3*(3*(3*(a*(m*n+m*n))))) by ring]
  refine cap_sum fun k => cap_sum fun i => cap_sum fun j => cap_sum fun l =>
    cap_mul (ha i j) ?_
  exact (abs_sub _ _).trans (add_le_add
    (cap_mul (hu k i l) (hv l k j)) (cap_mul (hu l k l) (hv k i j)))

#print axioms grad_bound
#print axioms linear_cap
#print axioms raised_near
#print axioms contract_cap
end ADM.Quantum.TorusStaticCurv
