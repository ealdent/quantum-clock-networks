import ModularTime.EndRecords

noncomputable section
namespace ModularTime.Endpoints
open Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {A B R : Op H}

variable {I K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable {P : I → Op H} {Q : I → Op K} {x : H} {y : K} {d : ℕ}

/-- Half-word agreement can be encoded by a real isometry on the reached
vectors. No complex isometry on the highest layer is needed. -/
def Half (P : I → Op H) (Q : I → Op K) (x : H) (y : K) (d : ℕ) :=
  ∀ m n : List I, m.length ≤ d → n.length ≤ d →
    (⟪op P m x,op P n x⟫_ℂ).re = (⟪op Q m y,op Q n y⟫_ℂ).re

theorem halve (p : ∀ i, Bit (P i)) (q : ∀ i, Bit (Q i))
    (h : Half P Q x y d) (l : List I) (bound : l.length ≤ 2*d) :
    moment P x l = moment Q y l := by
  have t := h (l.take d).reverse (l.drop d) (by simp) (by simp; omega)
  rw [mirror (fun i => (p i).sym),mirror (fun i => (q i).sym),
    List.reverse_reverse,← append,← append,List.take_append_drop] at t
  exact t

/-- Opposite parity forces all odd moments to vanish. -/
structure Grading (P : I → Op H) (x : H) where
  J : H →ₗ[ℂ] H
  sym : ∀ u v, ⟪J u,v⟫_ℂ=⟪u,J v⟫_ℂ
  fixed : J x=x
  reverses : ∀ i v, J (P i v) = -P i (J v)

theorem Grading.odd (g : Grading P x) (l : List I) (n : ℕ) (k : l.length=2*n+1) :
    moment P x l=0 := by
  have step : g.J (op P l x)=(-1:ℂ)^l.length • op P l x := by
    clear k
    induction l with
    | nil => simp [op,g.fixed]
    | cons i l ih =>
      rw [op,g.reverses,ih,map_smul,List.length_cons,pow_succ',mul_smul]
      simp
  rw [k,pow_succ,pow_mul] at step
  norm_num at step
  have eq := g.sym x (op P l x)
  rw [g.fixed,step,inner_neg_right] at eq
  have r := congrArg Complex.re eq
  rw [Complex.neg_re] at r
  unfold moment
  linarith

theorem same_records (p : ∀ i, Bit (P i)) (q : ∀ i, Bit (Q i))
    (a : Grading P x) (b : Grading Q y) (h : Half P Q x y d)
    (l : List I) (bound : l.length ≤ d+1) :
    ‖op (projs P) l x‖^2 = ‖op (projs Q) l y‖^2 := by
  apply records (n:=2*d+1) p q _ l (by omega)
  intro w hw
  by_cases k : w.length ≤ 2*d
  · exact halve p q h w k
  · rw [a.odd w d (by omega),b.odd w d (by omega)]

theorem run_eq (P : I → Op H) (l : List I) (x : H) :
    run (l.map P) x = op P l.reverse x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,run,ih,List.reverse_cons,append,op,op]

theorem high_moment (p : ∀ i, Bit (P i)) (a b : I) (l : List I) (x : H) :
    high P x a b l = moment P x (a::(l++(b::l.reverse))) := by
  rw [high,run_eq,run_eq,mirror (fun i => (p i).sym),List.reverse_reverse,
    (p a).sym,moment,op,append,op]

theorem isolate (p : ∀ i, Bit (P i)) (q : ∀ i, Bit (Q i))
    (h : Half P Q x y d) (a b : I) (l : List I) (length : l.length=d) :
    2^d * (corr P x a b l - corr Q y a b l) =
         high P x a b l - high Q y a b l := by
  rw [← length]
  apply subtract p q
  intro s hs
  rw [high_moment p,high_moment q]
  apply halve p q h
  simp only [List.length_cons,List.length_append,List.length_reverse]
  omega

end ModularTime.Endpoints

