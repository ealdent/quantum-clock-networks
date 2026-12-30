import ModularTime.OneCost

noncomputable section
namespace ModularTime.Horizon.Single
open Three Real
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K} {k : ℝ}


/-- A real combination of corresponding words through length n-2.
The two initial indices allow us to track the zero terms at lengths -2 and -1. -/
inductive Link (A : Lab J H) (B : Lab J K) : ℕ → H → K → Prop
  | nil (n : ℕ) : Link A B n 0 0
  | init : Link A B 2 A.g B.g
  | later {n x y} : Link A B n x y → Link A B (n+1) x y
  | add {n x y z w} : Link A B n x z → Link A B n y w → Link A B n (x+y) (z+w)
  | mul {n x y} (c : ℝ) : Link A B n x y → Link A B n (c • x) (c • y)
  | step {n x y} (i : J × Bool) :
      Link A B n x y → Link A B (n+1) (R A i x) (R B i y)

variable {m n a : ℕ} {x y : H} {z w : K}

theorem Link.sub (d : Link A B n x z) (e : Link A B n y w) :
    Link A B n (x-y) (z-w) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using (d.add (Link.mul (-1) e))

theorem Link.left (d : Link A B n x z) (p : Moments A B m) (t : List J)
    (h : n+t.length ≤ m+2) :
    ⟪x,applyWord A t A.g⟫_ℝ = ⟪z,applyWord B t B.g⟫_ℝ := by
  induction d generalizing t with
  | nil => simp
  | init => exact p t (by omega)
  | later _ ih => exact ih t (by omega)
  | add _ _ ih jh => rw [inner_add_left,inner_add_left,ih t h,jh t h]
  | mul c _ ih => rw [real_inner_smul_left,real_inner_smul_left,ih t h]
  | step i d ih =>
    simp only [R,LinearMap.smul_apply,real_inner_smul_left,refl_sym]
    exact congrArg (sign i.2 * ·) <| ih (i.1::t) (by simp; omega)

theorem Link.both (d : Link A B n x z) (e : Link A B a y w) (p : Moments A B m)
    (t : List J) (h : n+a+t.length ≤ m+4) :
    ⟪x,applyWord A t y⟫_ℝ = ⟪z,applyWord B t w⟫_ℝ := by
  induction e generalizing t with
  | nil => simp
  | init => exact d.left p t (by omega)
  | later _ ih => exact ih t (by omega)
  | add _ _ ih jh => rw [map_add,map_add,inner_add_right,inner_add_right,ih t h,jh t h]
  | mul c _ ih => rw [map_smul,map_smul,real_inner_smul_right,real_inner_smul_right,ih t h]
  | step i e ih =>
    simp only [R,LinearMap.smul_apply,map_smul,real_inner_smul_right,← applyWord.tail]
    rw [ih _ (by simp; omega)]

theorem Link.hit (d : Link A B n x z) (e : Link A B a y w) (p : Moments A B m)
    (i : J × Bool) (h : n+a ≤ m+3) :
    ⟪x,R A i y⟫_ℝ = ⟪z,R B i w⟫_ℝ :=
  d.both (e.step i) p [] (by simp; omega)

def word (A : Lab J H) (t : List (J × Bool)) := output A t.reverse A.g

theorem append (t u : List (J × Bool)) (x : H) :
    output A (t ++ u) x = output A u (output A t x) := by
  induction t generalizing x <;> simp_all only [List.nil_append,List.cons_append,output]

theorem word_cons (i : J × Bool) (t : List (J × Bool)) :
    word A (i::t) = (1/2:ℝ) • (word A t + R A i (word A t)) := by
  unfold word
  rw [List.reverse_cons,append,output,output,branches]
  rfl

structure Data (A : Lab J H) (B : Lab J K) (k : ℝ) (t : List (J × Bool)) : Prop where
  actual : Link A B (t.length+2) (word A t) (word B t)
  lo : Link A B t.length (word A t - (packet A k t).1) (word B t - (packet B k t).1)
  hi : Link A B (t.length+1) (word A t - (packet A k t).2) (word B t - (packet B k t).2)

theorem lo_eq (A : Lab J H) (k : ℝ) (i : J × Bool) (t : List (J × Bool)) :
    word A (i::t) - (packet A k (i::t)).1 =
    (1/2:ℝ) • ((word A t - (packet A k t).2) + R A i (word A t - (packet A k t).1)) := by
  simp only [word_cons,packet,move,map_sub]
  module

theorem hi_eq (A : Lab J H) (k : ℝ) (i : J × Bool) (t : List (J × Bool)) :
    word A (i::t) - (packet A k (i::t)).2 =
    (1/2:ℝ) • (word A t + R A i (word A t - (packet A k t).2) + k⁻¹ •
      (word A t - (word A t - (packet A k t).1))) := by
  simp only [word_cons,packet,move,map_sub]
  module

theorem data (A : Lab J H) (B : Lab J K) (k : ℝ) (t : List (J × Bool)) : Data A B k t := by
  induction t with
  | nil =>
    refine ⟨Link.init,?_,?_⟩ <;>
      simp only [word,List.reverse_nil,output,packet,sub_self] <;> exact Link.nil _
  | cons i t ih =>
    constructor
    · rw [word_cons,word_cons]
      exact .mul _ (ih.actual.later.add (ih.actual.step i))
    · rw [lo_eq,lo_eq]
      exact .mul _ (ih.hi.add (ih.lo.step i))
    · rw [hi_eq,hi_eq]
      exact .mul _ ((ih.actual.add (ih.hi.step i)).add
        (.mul _ (ih.actual.sub ih.lo.later.later)))

end ModularTime.Horizon.Single

