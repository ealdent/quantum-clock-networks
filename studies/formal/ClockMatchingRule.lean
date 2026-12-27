import Formal.ClockRelative

/-!
Converse for relative-time dynamics. If discarding the absolute
readings preserves the input density matrix at zero displacement, a
common tick acts by a scalar. Four sites suffice to test this.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

open scoped ComplexConjugate

variable {A D B : Type} [Fintype A] [Fintype D]
variable (l : Gate A) (r : Gate D) (f : Policy (graph n) B)
variable [Fintype B] (w : Spin A D)

omit [Fintype A] [Fintype D] in
theorem rank_one (u : Base n B → Spin A D) (P : ℕ → ℕ → ℝ)
    (pos : ∀ i j, 0 ≤ P i j) (c : ℂ)
    (eq : ∀ s t, reduce u P s t = c * w s * conj (w t))
    (z : Base n B) (e : P (reading z true) (reading z false) ≠ 0) (s t : A × D) :
    u z s * w t = u z t * w s := by
  let Q (y : Base n B) := P (reading y true) (reading y false) *
    Complex.normSq (u y s * w t - u y t * w s)
  have h : ∑ y, Q y = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero]
    calc
      _ = reduce u P s s * w t * conj (w t) + reduce u P t t * w s * conj (w s) -
          reduce u P s t * w t * conj (w s) - reduce u P t s * w s * conj (w t) := by
        simp only [Complex.ofReal_sum,Q,Complex.ofReal_mul,← Complex.mul_conj,map_sub,
          map_mul,reduce,sum_mul,← sum_add_distrib,← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by simp only [eq]; ring
  have p (y : Base n B) (_ : y ∈ univ) : 0 ≤ Q y :=
    mul_nonneg (pos ..) (Complex.normSq_nonneg _)
  have k := (sum_eq_zero_iff_of_nonneg p).mp h z (mem_univ _)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp ((mul_eq_zero.mp k).resolve_left e))

theorem matching_iff (hw : weight w = 1) (size : 4 ≤ n) :
    Matched l r w ↔ ∀ s t, reduce (state l r f w) (lag 0) s t =
      (mass n 0:ℂ) * w s * conj (w t) := by
  constructor
  · exact fun h s t => relative l r f w hw h 0 s t
  intro q
  let g := index (n:=n) (a:=1) (b:=1) size
  let z := branch f 0 (some g)
  have a : reading z true = 1 := (lengths f 0 g).1
  have b : reading z false = 1 := by
    rw [show reading z false = _ from (lengths f 0 g).2]
    simp only [hi,g,index]; omega
  have d : level f ≠ 0 := by
    apply Complex.normSq_pos.mp
    rw [level_sq]; exact one_div_pos.mpr (by exact_mod_cast count_pos f)
  have p : ∃ i, w i ≠ 0 := by
    by_contra! v; simp [weight,v] at hw
  obtain ⟨t,ht⟩ := p
  let c := evolve l r 1 1 w t / w t
  have rfl' : evolve l r 1 1 w = fun s => c * w s := by
    funext s
    have x := rank_one w _ _ (fun _ _ => by unfold lag; split <;> norm_num) _
      q z (by simp [a,b,lag]) s t
    have z0 : ValidAt f z := placed f _
    rw [at_valid _ _ _ _ _ z0,at_valid _ _ _ _ _ z0,a,b,
      mul_assoc,mul_assoc (level f)] at x
    unfold c
    rw [div_mul_eq_mul_div,eq_div_iff ht]
    exact mul_left_cancel₀ d x
  have k := evolve_norm l r 1 1 w
  rw [rfl',weight_scale,hw,mul_one] at k
  exact ⟨c,k,rfl'⟩

end ClockNetwork.Hands
