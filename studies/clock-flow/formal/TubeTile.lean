import ClockFlow.TubeSquare

/-! The square permitted by positive spectrum, translated and
rescaled independently along its two axes. -/
noncomputable section
namespace ClockFlow.Tube
open Complex Filter Topology Set MeasureTheory Metric
variable {s : Set ℂ} {z w d : ℂ} {a b h x y : ℝ}
variable {F G : ℂ × ℂ → ℂ} {n : ℕ}
variable {u v r i j : ℝ} {P : ℝ → ℝ → Prop}

def Solid (P : ℝ → ℝ → Prop) (a b x y : ℝ) :=
  ∀ i ∈ Icc a x, ∀ j ∈ Icc b y, P i j

def Span (P : ℝ → ℝ → Prop) :=
  ∀ a b x y, a < x → b < y →
    (∃ r : ℝ, 0 < r ∧ ∀ i ∈ Icc (0:ℝ) 1, ∀ j ∈ Icc (0:ℝ) 1,
       |j-i| < r → P (a+(x-a)*i) (b+(y-b)*j)) →
    Solid P a b x y

def chart (a b x y : ℝ) (z : ℂ × ℂ) :=
  ((a:ℂ)+↑(x-a)*z.1,(b:ℂ)+↑(y-b)*z.2)

theorem Face.rescale (p : Face h F) (u : a < x) (v : b < y) : Face h (F ∘ chart a b x y) := by
  refine ⟨p.sign,p.cont.comp (by unfold chart; fun_prop),?_⟩
  intro z w e l
  have c : DifferentiableAt ℂ (chart a b x y) (z,w) := by unfold chart; fun_prop
  apply DifferentiableAt.comp _ _ c
  apply p.diff
  · simp
    nlinarith [mul_pos (sub_pos.mpr u) e]
  simp
  nlinarith [mul_pos (sub_pos.mpr v) l]

def same (F G : ℂ × ℂ → ℂ) (x y : ℝ) := F (x,y)=G (x,y)

theorem tiles (p : Face 1 F) (q : Face (-1) G) : Span (same F G) := by
  intro a b x y u v s
  obtain ⟨r,e,l⟩ := s
  have g : Silent (F ∘ chart a b x y) (G ∘ chart a b x y) := by
    refine ⟨r,e,fun i hi j hj h => ?_⟩
    simpa only [Function.comp_apply,chart,same,ofReal_add,ofReal_mul] using l i hi j hj h
  have m : IsClosed {z : ℝ × ℝ | same F G z.1 z.2} := by
    apply isClosed_eq <;> have := p.cont <;> have := q.cont <;> fun_prop
  have w : Ioo a x ×ˢ Ioo b y ⊆ {z : ℝ × ℝ | same F G z.1 z.2} := by
    rintro ⟨i,j⟩ ⟨hi,hj⟩
    have f : (i-a)/(x-a) ∈ Ioo (0:ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr hi.1) (sub_pos.mpr u),
        (div_lt_one (sub_pos.mpr u)).mpr (sub_lt_sub_right hi.2 _)⟩
    have d : (j-b)/(y-b) ∈ Ioo (0:ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr hj.1) (sub_pos.mpr v),
        (div_lt_one (sub_pos.mpr v)).mpr (sub_lt_sub_right hj.2 _)⟩
    have t := square g (p.rescale u v) (q.rescale u v) f d
    change same F G i j
    simpa only [Function.comp_apply,chart,← ofReal_mul,← ofReal_add,
      mul_div_cancel₀ _ (sub_ne_zero.mpr u.ne'),mul_div_cancel₀ _ (sub_ne_zero.mpr v.ne'),
      add_sub_cancel,same] using t
  have t := closure_minimal w m
  rw [closure_prod_eq,closure_Ioo u.ne,closure_Ioo v.ne] at t
  exact fun i hi j hj => t (show (i,j) ∈ _ from ⟨hi,hj⟩)

theorem Span.swap (h : Span P) : Span (fun x y => P y x) := by
  rintro a b x y c d ⟨r,f,t⟩ i hi j hj
  apply h b a y x d c _ j hj i hi
  exact ⟨r,f,fun u g v l p => t _ l _ g (by rwa [abs_sub_comm])⟩

end ClockFlow.Tube
