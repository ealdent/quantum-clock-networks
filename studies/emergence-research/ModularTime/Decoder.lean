import ModularTime.Six

/-! Necessity of six distinguishable values in one fixed classical record.
The outcome maps can have arbitrary output dimension and ranks. -/
namespace ModularTime.Swap
open Real Finset
noncomputable section
variable {V W Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype Y]

theorem collapse (x a b c : W) (u v w t : Bool)
    (h₀ : x+a+b = (√3 * bit u) • c)
    (h₁ : x-a-b = (√3 * bit v) • c)
    (h₂ : -x+a-b = (√3 * bit w) • c)
    (h₃ : -x-a+b = (√3 * bit t) • c) :
    ∃ g : Tag, x = (√3 * component g 0) • c ∧
      a = (√3 * component g 1) • c ∧ b = (√3 * component g 2) • c := by
  have hx : x = (√3 * ((bit u+bit v)/2)) • c := by
    calc
      x = (1/2:ℝ) • ((x+a+b)+(x-a-b)) := by module
      _ = _ := by rw [h₀,h₁]; module
  have ha : a = (√3 * ((bit u+bit w)/2)) • c := by
    calc
      a = (1/2:ℝ) • ((x+a+b)+(-x+a-b)) := by module
      _ = _ := by rw [h₀,h₂]; module
  have hb : b = (√3 * ((bit u+bit t)/2)) • c := by
    calc
      b = (1/2:ℝ) • ((x+a+b)+(-x-a+b)) := by module
      _ = _ := by rw [h₀,h₃]; module
  by_cases e : c = 0
  · exact ⟨(0,true), by simp [e,hx], by simp [e,ha], by simp [e,hb]⟩
  have hz : (√3*(bit u + bit v + bit w + bit t)) • c = 0 := by
    calc
      _ = (√3 * bit u) • c + (√3 * bit v) • c + (√3 * bit w) • c +
          (√3 * bit t) • c := by module
      _ = _ := by rw [← h₀, ← h₁, ← h₂, ← h₃]; module
  have h := (mul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right e)).resolve_left
    (by positivity)
  obtain ⟨i,hi⟩ := balanced u v w t h
  refine ⟨(i,u), ?_⟩
  have l := hi (false,false)
  have m := hi (false,true)
  have n := hi (true,false)
  simp only [mask,bit, Bool.false_eq_true, if_false, if_true] at l m n
  rw [hx,ha,hb]
  have z : ∀ j : Fin 3, ∀ r : ℝ, (if i = j then bit u else -bit u) = r →
      (bit u + r)/2 = component (i,u) j := by
    intro j r hr
    rw [← hr, component]
    by_cases ij : i = j <;> simp [ij]
  have e0 := z 0 (bit v) (by
    by_cases j : i = 0 <;> by_cases k : i = 1 <;> simpa [j,k,bit] using l)
  have e1 := z 1 (bit w) (by
    by_cases j : i = 0 <;> by_cases k : i = 1 <;> simpa [j,k,bit] using m)
  have e2 := z 2 (bit t) (by
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
      norm_num [bit, show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,
        show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide] at n ⊢ <;> exact n)
  simp only [e0,e1,e2,and_self]

theorem orthogonal (M : Y → V →ₗ[ℝ] W) (c : V) (e : Fin 3 → V) (g : Y → Tag)
    (iso : ∀ u v, ∑ y, inner ℝ (M y u) (M y v) = inner ℝ u v)
    (r : ∀ i y, M y (e i) = (√3 * component (g y) i) • M y c)
    (i j : Fin 3) (ne : i ≠ j) : inner ℝ (e i) (e j) = 0 := by
  rw [← iso]
  refine sum_eq_zero fun y _ => ?_
  rw [r,r]
  by_cases u : (g y).1 = i
  · simp [component, u, ne]
  · simp [component, u]

/-- Isometric square-root effects, with a single label-independent
measurement. The four equality equations are the branch conditions from
exact_bound, after applying each outcome map and setting w = 0. -/
theorem required (M : Y → V →ₗ[ℝ] W)
    (iso : ∀ u v, ∑ y, inner ℝ (M y u) (M y v) = inner ℝ u v)
    (x a b c : V) (hx : ‖x‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (cx : inner ℝ c x = 0) (ca : inner ℝ c a = -inner ℝ x b) (cb : inner ℝ c b = inner ℝ x a)
    (τ : Y → Outcome → Bool)
    (hit : ∀ y k, M y (common x a b 0 k) = (√3*bit (τ y k)) • M y c) :
    6 ≤ Fintype.card Y := by
  let e (i : Fin 3) := if i = 0 then x else if i = 1 then a else b
  have ex : e 0 = x := by simp [e]
  have ea : e 1 = a := by simp [e]
  have eb : e 2 = b := by simp [e,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
  have h (y : Y) : ∃ g : Tag, ∀ i, M y (e i) = (√3 * component g i) • M y c := by
    have k := collapse (M y x) (M y a) (M y b) (M y c)
      (τ y (true,true)) (τ y (false,false)) (τ y (false,true)) (τ y (true,false))
    have t := hit y
    have k' := k
      (by simpa [common,bit] using t (true,true))
      (by simpa [common,bit,sub_eq_add_neg] using t (false,false))
      (by simpa [common,bit,sub_eq_add_neg] using t (false,true))
      (by simpa [common,bit,sub_eq_add_neg] using t (true,false))
    obtain ⟨g,h0,h1,h2⟩ := k'
    refine ⟨g,fun i => ?_⟩
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · rwa [ex]
    · rwa [ea]
    · rwa [eb]
  let g := fun y => (h y).choose
  have r : ∀ i y, M y (e i) = (√3 * component (g y) i) • M y c :=
    fun i y => (h y).choose_spec i
  have xa := orthogonal M c e g iso r 0 1 (by decide)
  have xb := orthogonal M c e g iso r 0 2 (by decide)
  rw [ex,ea] at xa
  rw [ex,eb] at xb
  have n (i : Fin 3) : ‖e i‖ = 1 := by
    unfold e
    split_ifs <;> assumption
  have cent (i : Fin 3) : inner ℝ c (e i) = 0 := by
    unfold e
    split_ifs <;> simp [cx,ca,cb,xa,xb]
  refine (six g (fun y => M y c) (fun i y => M y (e i)) r ?_ ?_).1
  · intro i
    simpa only [real_inner_self_eq_norm_sq,n,one_pow] using iso (e i) (e i)
  · intro i
    exact (iso c (e i)).trans (cent i)

end
end ModularTime.Swap
