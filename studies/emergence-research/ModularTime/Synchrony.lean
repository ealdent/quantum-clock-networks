import ModularTime.Readability

/-! Two clocks. Cross-readings lock the relative scale exactly when
the cross score has contrast. Also a finite shift-window bound. -/
namespace ModularTime.Ruler
open Set
noncomputable section
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
variable {f h : ℝ → X} {g k : ℝ → Y} {B : X → Y → ℝ} {ε : ℝ}

def together (f : ℝ → X) (g : ℝ → Y) (B : X → Y → ℝ) :=
  ∀ t s r, B (f (t+r)) (g (s+r)) = B (f t) (g s)

def compare (h : ℝ → X) (k : ℝ → Y) (B : X → Y → ℝ) (ε r : ℝ) :=
  ∀ t s, |B (h (t+r)) (k (s+r)) - B (h t) (k s)| ≤ ε

omit [MetricSpace X] [MetricSpace Y] in
theorem transfer (same : together f g B)
    {a b c d : ℝ} (u : ∀ t, h t = f (a+c*t)) (v : ∀ t, k t = g (b+d*t))
    (nz : c ≠ 0) (ne : d ≠ 0) {r : ℝ} (test : compare h k B ε r) (x : ℝ) :
    |B (f (x+(c-d)*r)) (g 0)-B (f x) (g 0)| ≤ ε := by
  have w := test ((x-a)/c) (-b/d)
  rw [u,v,u,v,mul_add,mul_add,mul_div_cancel₀ _ nz,mul_div_cancel₀ _ ne,
    show a+((x-a)+c*r) = x+(c-d)*r+d*r by ring,
    show b+(-b+d*r) = 0+d*r by ring, same,add_sub_cancel,add_neg_cancel] at w
  exact w

omit [MetricSpace X] [MetricSpace Y] in
theorem drift (same : together f g B)
    {a b c d L : ℝ} (u : ∀ t, h t = f (a+c*t)) (v : ∀ t, k t = g (b+d*t))
    (nz : c ≠ 0) (ne : d ≠ 0) (test : ∀ r, |r| ≤ L → compare h k B ε r)
    {x y : ℝ} (signal : ε < |B (f y) (g 0)-B (f x) (g 0)|) (tol : 0 ≤ ε) :
    |c-d| * L < |y-x| := by
  by_contra! l
  by_cases eq : c-d = 0
  · rw [eq,abs_zero,zero_mul] at l
    have j := sub_eq_zero.mp (abs_nonpos_iff.mp l)
    rw [j,sub_self,abs_zero] at signal
    exact (not_lt.mpr tol) signal
  have z : |(y-x)/(c-d)| ≤ L := by
    rw [abs_div,div_le_iff₀' (abs_pos.mpr eq)]
    exact l
  have m := transfer same u v nz ne (test _ z) x
  rw [mul_div_cancel₀ _ eq,add_sub_cancel] at m
  exact (not_lt.mpr m) signal

theorem synchrony (p : Dial f) (q : Dial g) (p' : Dial h) (q' : Dial k)
    (left : range h ⊆ range f) (right : range k ⊆ range g)
    (same : together f g B)
    (test : ∀ r, compare h k B ε r)
    {x y : ℝ} (signal : ε < |B (f y) (g 0)-B (f x) (g 0)|) :
    ∃ a b c : ℝ, c ≠ 0 ∧ (∀ t, h t = f (a+c*t)) ∧ ∀ t, k t = g (b+c*t) := by
  obtain ⟨a,e⟩ := left (mem_range_self 0)
  obtain ⟨b,w⟩ := right (mem_range_self 0)
  obtain ⟨c,nz,s⟩ := ruler p' p left 0 a e.symm
  obtain ⟨d,ne,t⟩ := ruler q' q right 0 b w.symm
  simp only [sub_zero] at s t
  have eq : c = d := by
    by_contra g
    have m := transfer same s t nz ne (test ((y-x)/(c-d))) x
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr g),add_sub_cancel] at m
    exact (not_lt.mpr m) signal
  exact ⟨a,b,c,nz,s,by rwa [eq]⟩

end
end ModularTime.Ruler
