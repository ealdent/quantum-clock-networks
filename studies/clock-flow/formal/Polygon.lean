import ClockFlow.Turn

/-! The ordered inverse form on closed complex edges. The imaginary
term is minus four times their signed polygon area. -/
noncomputable section
namespace ClockFlow.Scale
open Complex
open scoped ComplexConjugate
variable {s t : ℝ} {l : List ℝ} {u : List ℂ} {z w : ℂ}

def dot : List ℝ → List ℝ → ℝ
  | s::l, t::m => s*t + dot l m
  | _, _ => 0

def squares (u : List ℂ) := u.map normSq

def area4 : List ℂ → ℝ
  | [] => 0
  | z::u => 2*(conj z * u.sum).im + area4 u

def form (l : List ℝ) (u : List ℂ) := dot l (squares u) - area4 u

def Live (u : List ℂ) := ∃ z ∈ u, z ≠ 0

def Ground (l : List ℝ) :=
  ∀ u : List ℂ, u.length = l.length → u.sum = 0 → Live u → 0 < form l u

def Stable (l : List ℝ) :=
  ∀ u : List ℂ, u.length = l.length → u.sum = 0 → 0 ≤ form l u

def defect (s t : ℝ) (z w : ℂ) := (s+I)*z - (t-I)*w

theorem area_merge (z w : ℂ) (u : List ℂ) :
    area4 (z::w::u) = 2*(conj z*w).im + area4 ((z+w)::u) := by
  simp only [area4,List.sum_cons,mul_add,map_add,add_mul,add_im]
  ring

theorem two (h : 0 < s+t) (z w : ℂ) :
    s*normSq z + t*normSq w - 2*(conj z*w).im =
    merge s t * normSq (z+w) + normSq (defect s t z w)/(s+t) := by
  simp only [defect,merge,normSq_apply,add_re,add_im,sub_re,sub_im,mul_re,mul_im,
    ofReal_re,ofReal_im,conj_re,conj_im,I_im,I_re]
  field_simp
  ring

theorem combine (h : 0 < s+t) (l : List ℝ) (z w : ℂ) (u : List ℂ) :
    form (s::t::l) (z::w::u) =
    form (merge s t :: l) ((z+w)::u) + normSq (defect s t z w)/(s+t) := by
  rw [form,area_merge,form]
  simp only [squares,List.map_cons,dot]
  linear_combination two h z w

theorem join_live (m : Live ((z+w)::u)) : Live (z::w::u) := by
  obtain ⟨v,a,b⟩ := m
  rcases List.mem_cons.mp a with rfl|a
  · by_cases e : z = 0
    · exact ⟨w,by simp,by simpa [e] using b⟩
    exact ⟨z,by simp,e⟩
  exact ⟨v,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a),b⟩

theorem vanish (h : 0 < s+t) (e : defect s t z w = 0) (a : z+w = 0) :
    z = 0 ∧ w = 0 := by
  have n : (s : ℂ)+t ≠ 0 := by exact_mod_cast h.ne'
  have eq : ((s : ℂ)+t)*z = 0 := by
    unfold defect at e
    linear_combination e + ((t : ℂ)-I)*a
  have z0 := (mul_eq_zero.mp eq).resolve_left n
  exact ⟨z0,by simpa [z0] using a⟩

theorem optimal_split (h : 0 < s+t) (v : ℂ) :
    ∃ z w, z+w = v ∧ defect s t z w = 0 := by
  have n : (s : ℂ)+t ≠ 0 := by exact_mod_cast h.ne'
  refine ⟨((t:ℂ)-I)*v/(s+t),((s:ℂ)+I)*v/(s+t),?_,?_⟩
  · field_simp
    ring
  unfold defect
  field_simp
  ring

theorem radii (h : 0 < s+t) (e : defect s t z w = 0) :
    (1+s^2)*normSq z = (1+(merge s t)^2)*normSq (z+w) ∧
    (1+t^2)*normSq w = (1+(merge s t)^2)*normSq (z+w) := by
  have a : ((s:ℂ)+t)*z = (t-I)*(z+w) := by unfold defect at e; linear_combination e
  have b : ((s:ℂ)+t)*w = (s+I)*(z+w) := by unfold defect at e; linear_combination -e
  have m : normSq ((s:ℂ)+t) = (s+t)^2 := by simp [normSq_apply,pow_two]
  have r : normSq ((t:ℂ)-I) = 1+t^2 := by simp [normSq_apply]; ring
  have q : normSq ((s:ℂ)+I) = 1+s^2 := by simp [normSq_apply]; ring
  have A := congrArg normSq a
  have B := congrArg normSq b
  rw [normSq_mul,normSq_mul,m,r] at A
  rw [normSq_mul,normSq_mul,m,q] at B
  constructor
  · rw [merge]; field_simp; linear_combination (1+s^2)*A
  rw [merge]; field_simp; linear_combination (1+t^2)*B

end ClockFlow.Scale
