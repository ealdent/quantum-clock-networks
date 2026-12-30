import ModularTime.Record
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp

/-! Four real coordinates suffice. The coordinate vectors are the
entangled input, its two sign images, and its ordered product image. -/
namespace ModularTime.Swap.Example
open Real Finset
noncomputable section

abbrev H := EuclideanSpace ℝ (Fin 4)
def vec (u v w t : ℝ) : H := WithLp.toLp 2 ![u,v,w,t]
def bell : H := vec 1 0 0 0

def A : H →ₗ[ℝ] H where
  toFun v := vec (v 1) (v 0) (-v 3) (-v 2)
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [vec,add_comm]
  map_smul' r x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [vec]

def B : H →ₗ[ℝ] H where
  toFun v := vec (v 2) (v 3) (v 0) (v 1)
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [vec]
  map_smul' r x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [vec]

theorem sharpA : Sign A := by
  constructor
  · intro v
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [A,vec]
  · intro u v
    simp [PiLp.inner_apply, Fin.sum_univ_four,A,vec]
    ring

theorem sharpB : Sign B := by
  constructor
  · intro v
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [B,vec]
  · intro u v
    simp [PiLp.inner_apply, Fin.sum_univ_four,B,vec]
    ring

theorem unit : ‖bell‖ = 1 := by
  have h : ‖bell‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp [PiLp.inner_apply,Fin.sum_univ_four,bell,vec]
  nlinarith only [h,norm_nonneg bell]

def M (t : Tag) : H →ₗ[ℝ] ℝ where
  toFun v := (v 3 + √3 * bit t.2 * v t.1.castSucc) / √6
  map_add' x y := by simp only [PiLp.add_apply]; ring
  map_smul' r x := by simp; ring

theorem complete (u v : H) :
    ∑ t, inner ℝ (M t u) (M t v) = inner ℝ u v := by
  have p : √6 ≠ 0 := by positivity
  have h (i : Fin 3) : ∑ b, inner ℝ (M (i,b) u) (M (i,b) v) =
      (u 3 * v 3) / 3 + (u i.castSucc * v i.castSucc) := by
    simp [M,bit]
    field_simp
    ring_nf
    simp only [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [h]
  simp [PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_four]
  ring

def decideFirst (t : Tag) (k : Outcome) :=
  t.2 == (if t.1 = 0 then k.1 == k.2 else if t.1 = 1 then k.2 else k.1)

theorem anti : plus A B bell = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [plus,A,B,bell,vec]

theorem c_form : minus A B bell = vec 0 0 0 1 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [minus,A,B,bell,vec]
  norm_num

theorem d_form (k : Outcome) : common bell (A bell) (B bell) 0 k =
    vec (bit k.1 * bit k.2) (bit k.2) (bit k.1) 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [common,A,B,bell,vec]

theorem exact_gap (k : Outcome) (t : Tag) :
    gap A B bell k (M t) (decideFirst t k) = 0 := by
  obtain ⟨i,b⟩ := t
  rw [gap,anti,c_form,d_form]
  have h : bit (decideFirst (i,b) k) = mask i b k := by
    obtain ⟨u,v⟩ := k
    fin_cases i <;> cases b <;> cases u <;> cases v <;> norm_num [bit,mask,decideFirst]
  rw [h]
  fin_cases i <;> simp [M,mask,vec] <;> ring

theorem attained :
    Fintype.card Tag = 6 ∧ fair A B bell (fun _ => M) decideFirst = top :=
  ⟨by simp [Tag], (optimal A B sharpA sharpB bell unit (fun _ => M)
    (fun _ u => by simpa only [real_inner_self_eq_norm_sq] using complete u u)
      decideFirst).2.mpr ⟨anti,exact_gap⟩⟩

end
end ModularTime.Swap.Example
