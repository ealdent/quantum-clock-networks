import ClockFlow.PairRoute
import ClockFlow.CostWord

/-! Transport a control through a permutation which leaves the target
untouched. The blank word and its orthogonal complement are reducing. -/
noncomputable section
namespace ClockFlow.TwoSite
open Matrix Finset Rungs Cells
variable {n : ℕ} {E : Links n}

theorem operator_ext {U V : Table n}
    (h : ∀ (v : Word n → ℂ) (s : Word n), (U *ᵥ v) s = (V *ᵥ v) s) : U=V :=
  Matrix.ext_of_mulVec_single fun _ => funext (h _)

theorem gate_row (k : Fin n) (f : Word n → Bool) (U : Qubit) (v : Word n → ℂ) (s : Word n) :
    (gate k f U *ᵥ v) s =
      if f s then ∑ b, U (s k) b * v (set s k b) else v s := by
  rw [gate,row]
  split_ifs <;> simp [Matrix.one_apply,ite_mul]

theorem carry (k : Fin n) (f : Word n → Bool) (U : Qubit)
    (e : Word n → Word n) (a : Function.Involutive e) (b : ∀ s, e s k=s k)
    (c : ∀ s q, e (set s k q) = set (e s) k q) :
    pull e * gate k f U * pull e = gate k (fun s => f (e s)) U := by
  apply operator_ext
  intro v s
  rw [← mulVec_mulVec,← mulVec_mulVec,pull_row,gate_row,gate_row]
  simp only [pull_row,b,c,a _]

theorem route_control {i j : Fin n} (h : i≠j) (path : Relation.ReflTransGen E i j)
    (U : Qubit) (r : Reversible U) : Joint E (gate j (readAt i) U) := by
  induction path with
  | refl => contradiction
  | @tail x y first e ih =>
    by_cases w : i=x
    · subst x
      exact Joint.controlled i y e h U r
    by_cases d : x=y
    · subst y; exact ih h
    have b (s : Word n) : exchange i x s y=s y := by
      simp [exchange,Equiv.swap_apply_of_ne_of_ne (Ne.symm h) (Ne.symm d)]
    have c (s : Word n) (q : Bool) :
        exchange i x (set s y q)=set (exchange i x s) y q := by
      funext k
      by_cases a : k=y
      · subst k; rw [b,see,see]
      have m : Equiv.swap i x k ≠ y := by
        rw [← Equiv.swap_apply_of_ne_of_ne (Ne.symm h) (Ne.symm d)]
        exact fun z => a ((Equiv.swap i x).injective z)
      exact (away s q m).trans (away (exchange i x s) q a).symm
    have u := route first
    have v := (u.mul (Joint.controlled x y e d U r)).mul u
    rw [carry _ _ _ _ (exchange_inv i x) b c] at v
    simpa only [readAt,exchange,Equiv.swap_apply_right] using v

def Blank (U : Table n) := ∀ t, U (emptyWord n) t = if emptyWord n=t then 1 else 0

theorem blank_mul {U V : Table n} (u : Blank U) (v : Blank V) : Blank (U*V) := by
  intro t
  simp only [mul_apply,u _,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true,v t]

theorem Joint.blank {U : Table n} (u : Joint E U) : Blank U := by
  induction u with
  | one => intro s; rw [one_apply]
  | swap i j _ => exact fun t => rfl
  | controlled i j _ h V r =>
    intro t
    have v := gate_row j (readAt i) V (fun s => if s=t then 1 else 0) (emptyWord n)
    simp only [mulVec,dotProduct,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true] at v
    simpa [readAt,emptyWord] using v
  | mul _ _ a b => exact blank_mul a b

theorem Joint.column {U : Table n} (u : Joint E U) (s : Word n) :
    U s (emptyWord n) = if s=emptyWord n then 1 else 0 := by
  have h := congrArg star (u.adjoint.blank s)
  simpa [eq_comm] using h

end ClockFlow.TwoSite
