import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace ModularTime.HiddenLine
open Set Real Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {X : Type*}

/-- All the squared norms of finite probability averages,
expressed solely in the kernel. -/
def averages (d : X → X → ℝ) : Set ℝ :=
  {a | ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (t : ι → X),
   (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
   ∑ i, ∑ j, w i * (w j * d (t i) (t j)) = a}

def kernel (h : X → H) (s t : X) := ⟪h s,h t⟫_ℝ

theorem average_norm {ι : Type} [Fintype ι] (h : X → H) (w : ι → ℝ) (t : ι → X) :
    ‖∑ i, w i • h (t i)‖^2 = ∑ i, ∑ j, w i * (w j * kernel h (t i) (t j)) := by
  simp only [← real_inner_self_eq_norm_sq,sum_inner,inner_sum,
    real_inner_smul_right,kernel,real_inner_comm,mul_left_comm]

theorem averages_eq (h : X → H) :
    averages (kernel h) = (fun x : H => ‖x‖^2) '' convexHull ℝ (range h) := by
  ext a
  constructor
  · rintro ⟨ι,inst,w,t,b,c,rfl⟩
    exact ⟨_,mem_convexHull_of_exists_fintype w (fun i => h (t i)) b c
      (fun _ => mem_range_self _) rfl,average_norm h w t⟩
  rintro ⟨x,p,rfl⟩
  obtain ⟨ι,inst,w,z,b,c,d,e⟩ := mem_convexHull_iff_exists_fintype.mp p
  choose t g using d
  refine ⟨ι,inst,w,t,b,c,?_⟩
  rw [← average_norm,← e]
  simp_rw [g]

theorem keeps (h : X → H) (T : H ≃ₗᵢ[ℝ] H) (perm : ∀ t, T (h t) ∈ range h) :
    MapsTo T (closure (convexHull ℝ (range h))) (closure (convexHull ℝ (range h))) := by
  have y : MapsTo T (convexHull ℝ (range h)) (convexHull ℝ (range h)) := by
    intro u hu
    obtain ⟨ι,inst,w,z,b,c,d,e⟩ := mem_convexHull_iff_exists_fintype.mp hu
    refine mem_convexHull_of_exists_fintype w (fun i => T (z i)) b c ?_ ?_
    · intro i
      obtain ⟨t,g⟩ := d i
      change T (z i) ∈ _
      rw [← g]
      exact perm _
    rw [← e,map_sum]
    simp_rw [map_smul]
  exact y.closure T.continuous

theorem coordinates (h : X → H) (v : H) (c : ℝ) (e : ∀ t, ⟪v,h t⟫_ℝ = c) :
    ∀ x ∈ closure (convexHull ℝ (range h)), ⟪v,x⟫_ℝ = c := by
  have d : convexHull ℝ (range h) ⊆ {x : H | ⟪v,x⟫_ℝ = c} := by
    intro u hu
    obtain ⟨ι,inst,w,z,b,t,s,g⟩ := mem_convexHull_iff_exists_fintype.mp hu
    have k (i : ι) : ⟪v,z i⟫_ℝ = c := by
      obtain ⟨j,y⟩ := s i
      rw [← y,e]
    change ⟪v,u⟫_ℝ = c
    rw [← g,inner_sum]
    simp_rw [real_inner_smul_right,k,← Finset.sum_mul,t,one_mul]
  intro x hx
  exact closure_minimal d (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hx

end ModularTime.HiddenLine

