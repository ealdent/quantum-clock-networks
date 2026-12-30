import ModularTime.EndExpand

noncomputable section
namespace ModularTime.Endpoints
open Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {A B R : Op H}

variable {I K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem top (l : List I) (f g : List I → ℝ)
    (small : ∀ s, s.length < l.length → f s = g s) :
    (l.sublists'.map f).sum - (l.sublists'.map g).sum = f l-g l := by
  induction l generalizing f g with
  | nil => simp
  | cons a l ih =>
    have short : l.sublists'.map f=l.sublists'.map g :=
      List.map_congr_left (fun s t => small s (Nat.lt_succ_of_le
        (List.mem_sublists'.mp t).length_le))
    simp only [List.sublists'_cons,List.map_append,List.sum_append,List.map_map,short,
      add_sub_add_left_eq_sub]
    exact ih (f ∘ List.cons a) (g ∘ List.cons a)
      (fun s h => small (a::s) (Nat.succ_lt_succ h))

def corr (P : I → Op H) (x : H) (a b : I) (l : List I) :=
  signed (P a) (read (P b) (l.map P)) x

def high (P : I → Op H) (x : H) (a b : I) (l : List I) :=
  (⟪run (l.map P) (P a x),P b (run (l.map P) x)⟫_ℂ).re

theorem expand {P : I → Op H} (p : ∀ i, Bit (P i))
    (x : H) (a b : I) (l : List I) :
    2^l.length * corr P x a b l = (l.sublists'.map (high P x a b)).sum := by
  have t : ∀ F ∈ l.map P, Bit F := by
    intro F h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact p i
  simpa only [List.sublists'_map,List.map_map,Function.comp_def,List.length_map,
    corr,high] using expansion (P a) (p b) t x

/-- If every proper shorter contribution agrees, the scaled endpoint
correlation difference is exactly the longest real word difference. -/
theorem subtract {P : I → Op H} {Q : I → Op K} (p : ∀ i, Bit (P i)) (q : ∀ i, Bit (Q i))
    (x : H) (y : K) (a b : I) (l : List I)
    (small : ∀ s : List I, s.length < l.length → high P x a b s = high Q y a b s) :
    2^l.length * (corr P x a b l - corr Q y a b l) =
         high P x a b l - high Q y a b l := by
  rw [mul_sub,expand p,expand q]
  exact top _ _ _ small

end ModularTime.Endpoints

