import ModularTime.Marks

/-! Angular cancellation for matrix entries whose marks overlap. -/
namespace ModularTime.Mixed
open Real Finset ClockStationary
noncomputable section
variable {I J T : Type} [Fintype J] [Fintype T]
  {A : Dates T} {x : I → ℝ} {u : I → J → ℂ} {d : ℝ}

structure Coupled (A : Dates T) (x : I → ℝ) (u : I → J → ℂ) : Prop where
  unit : ∀ i, size (u i) = 1
  zeros : ∀ i j, i ≠ j → dot (u i) (u j) ≠ 0 → x i ≠ x j ∧ A.zero (x i-x j)

structure Gap (A : Dates T) (x : I → ℝ) (u : I → J → ℂ) (d : ℝ) : Prop
    extends Coupled A x u where
  lo : 0 ≤ d
  hi : d ≤ 1/3
  sep : ∀ i j, i ≠ j → dot (u i) (u j) ≠ 0 → 1+d ≤ |x i-x j|
  root : d < 1/3 → A.zero (1+d)

theorem Coupled.minimum [Fintype I] (h : Coupled A x u) :
    ∃ d, Gap A x u d ∧ (d < 1/3 →
      ∃ i j, i ≠ j ∧ dot (u i) (u j) ≠ 0 ∧ |x i-x j| = 1+d) := by
  classical
  let s := (univ : Finset (I × I)).filter fun q => q.1 ≠ q.2 ∧ dot (u q.1) (u q.2) ≠ 0
  rcases s.eq_empty_or_nonempty with e|e
  · refine ⟨1/3,⟨h,by norm_num,le_rfl,?_,fun a => a.false.elim⟩,fun a => a.false.elim⟩
    intro i j ne ij
    have t : (i,j) ∈ s := mem_filter.mpr ⟨mem_univ _,ne,ij⟩
    simp [e] at t
  obtain ⟨⟨i,j⟩,ij,m⟩ := s.exists_min_image (fun q => |x q.1-x q.2|) e
  obtain ⟨ne,a⟩ := (mem_filter.mp ij).2
  obtain ⟨p,z⟩ := h.zeros i j ne a
  have w := (A.even _).mpr z
  have g := A.spacing (abs_pos.mpr (sub_ne_zero.mpr p)) w
  let r := min (|x i-x j|-1) (1/3)
  have l : 1+r ≤ |x i-x j| := by linarith [show r ≤ |x i-x j|-1 from min_le_left _ _]
  have first (hr : r < 1/3) : 1+r = |x i-x j| := by
    have lt : |x i-x j|-1 < 1/3 := by
      by_contra! v
      simp [r,min_eq_right v] at hr
    unfold r
    rw [min_eq_left lt.le]
    ring
  refine ⟨r,⟨h,le_min (by linarith) (by norm_num),min_le_right _ _,?_,?_⟩,?_⟩
  · intro a b e t
    exact l.trans (m (a,b) (mem_filter.mpr ⟨mem_univ _,e,t⟩))
  · intro hr; rwa [first hr]
  · exact fun hr => ⟨i,j,ne,a,(first hr).symm⟩

theorem Coupled.gap [Fintype I] (h : Coupled A x u) :
    ∃ d, Gap A x u d := by
  obtain ⟨r,g,_⟩ := h.minimum
  exact ⟨r,g⟩

theorem Gap.shift (g : Gap A x u d) (a : ℝ) :
    Gap A (fun i => x i-a) u d := by
  refine ⟨⟨g.unit,?_⟩,g.lo,g.hi,?_,g.root⟩
  · intro i j ne v
    simpa only [sub_left_inj,sub_sub_sub_cancel_right,ne_eq] using g.zeros i j ne v
  · intro i j ne v
    simpa only [sub_sub_sub_cancel_right] using g.sep i j ne v

theorem disjoint_zero {g h : ℝ} (z : A.zero g) (y : A.zero h)
    (hg : 0 < g) (a : g < h) (b : h+g < 4) : False := by
  have strict (t) (p : 0 < A.y t) : cos (h*A.y t) < cos (g*A.y t) := by
    have u : 0 < sin ((h*A.y t+g*A.y t)/2) := sin_pos_of_pos_of_lt_pi
      (by have hh := hg.trans a;positivity) (by
        linarith only [mul_lt_mul_of_pos_right b p,A.hi t])
    have v : 0 < sin ((h*A.y t-g*A.y t)/2) := sin_pos_of_pos_of_lt_pi
      (by linarith only [mul_lt_mul_of_pos_right a p]) (by
        linarith only [mul_lt_mul_of_pos_right b p,A.hi t,mul_pos hg p])
    rw [← sub_neg,cos_sub_cos]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) u) v
  obtain ⟨t,ht⟩ := A.exists_pos z
  have m : ∑ i, A.w i*cos (h*A.y i) < ∑ i, A.w i*cos (g*A.y i) := by
    refine sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (A.pos i).le)
      ⟨t,mem_univ _,mul_lt_mul_of_pos_left (strict t ht) (A.pos t)⟩
    rcases (A.lo i).eq_or_lt with e|e
    · simp [← e]
    · exact (strict _ e).le
  unfold Dates.zero at y z
  linarith only [m,y,z]

theorem Gap.short (g : Gap A x u d) (i j : I) (ne : i ≠ j)
    (p : |x i-x j| < 1+d) : dot (u i) (u j) = 0 :=
  Classical.byContradiction fun k => p.not_ge (g.sep i j ne k)

theorem Gap.bin (g : Gap A x u d) (s : Finset I) (b : J → ℂ)
    (p : ∀ i ∈ s, ∀ j ∈ s, |x i-x j| < 1+d) : ∑ i ∈ s, weights u b i ≤ size b :=
  bessel s u b g.unit (fun i hi j hj ne => g.short i j ne (p i hi j hj))

theorem Gap.range (g : Gap A x u d) (s : Finset I) (b : J → ℂ) {l r : ℝ}
    (hr : l ≤ r) (p : ∀ i ∈ s, l ≤ x i ∧ x i ≤ r) :
    ∑ i ∈ s, weights u b i ≤ (r-l+1)*size b := by
  classical
  induction s using Finset.strongInductionOn generalizing l with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|ne
    · rw [e,sum_empty]
      exact mul_nonneg (by linarith) (nonneg _)
    obtain ⟨i,hi,lo⟩ := s.exists_min_image x ne
    let f j := x j < x i + 1
    have sub : s.filter (fun j => ¬ f j) ⊂ s :=
      ⟨filter_subset _ _,fun e => (mem_filter.mp (e hi)).2 (by unfold f;linarith)⟩
    have z := g.bin (s.filter f) b (by
      intro j hj k hk
      obtain ⟨u,v⟩ := mem_filter.mp hj
      obtain ⟨y,w⟩ := mem_filter.mp hk
      unfold f at v w
      rw [abs_lt]
      constructor <;> linarith [lo j u,lo k y,g.lo])
    have a : ∑ j ∈ s.filter (fun j => ¬ f j), weights u b j ≤ (r-l)*size b := by
      rcases (s.filter (fun j => ¬ f j)).eq_empty_or_nonempty with e|⟨k,hk⟩
      · rw [e,sum_empty]
        exact mul_nonneg (sub_nonneg.mpr hr) (nonneg _)
      have h (j) (hj : j ∈ s.filter fun j => ¬ f j) : l+1 ≤ x j ∧ x j ≤ r := by
        obtain ⟨a,b⟩ := mem_filter.mp hj
        exact ⟨by unfold f at b;linarith [(p i hi).1],(p j a).2⟩
      simpa only [show r-(l+1)+1 = r-l by ring] using ih _ sub ((h k hk).1.trans (h k hk).2) h
    rw [← sum_filter_add_sum_filter_not s f]
    linarith only [a,z]

theorem Gap.center [Fintype I] (g : Gap A x u d) (b : J → ℂ) :
    ∑ i with |x i| < radius d, weights u b i ≤ 2 * size b := by
  classical
  let s := univ.filter (fun i => |x i| < radius d)
  let f i := x i < -radius d+(1+d) ∨ -radius d+2*(1+d) ≤ x i
  have loc (i) (e : i ∈ s) : -radius d < x i ∧ x i < radius d :=
    abs_lt.mp (mem_filter.mp e).2
  have a := bessel (s.filter f) u b g.unit (by
    intro i hi j hj ne
    obtain ⟨l,p⟩ := mem_filter.mp hi
    obtain ⟨r,q⟩ := mem_filter.mp hj
    have ix := loc i l
    have jx := loc j r
    have lim : |x i-x j| < 2*radius d := by rw [abs_lt];constructor <;> linarith
    by_contra z
    have v := g.sep i j ne z
    have w : 1+d < |x i-x j| := by
      unfold f radius at p q
      unfold radius at ix jx
      rcases p with p|p <;> rcases q with q|q <;>
        rcases le_total (x i) (x j) with e|e
      all_goals first | rw [abs_of_nonpos (sub_nonpos.mpr e)] at v ⊢
                      | rw [abs_of_nonneg (sub_nonneg.mpr e)] at v ⊢
      all_goals linarith [g.lo]
    have h : d < 1/3 := by
      by_contra! m
      unfold f radius at p q
      unfold radius at ix jx
      rw [lt_abs] at w
      rcases p with p|p <;> rcases q with q|q <;> rcases w with w|w <;> linarith
    apply disjoint_zero (g.root h) ((A.even _).mpr (g.zeros i j ne z).2)
      (by linarith [g.lo]) w
    unfold radius at lim
    linarith)
  have z := g.bin (s.filter (fun i => ¬ f i)) b (by
    intro i hi j hj
    have a := (mem_filter.mp hi).2
    have v := (mem_filter.mp hj).2
    unfold f at a v
    push Not at a v
    rw [abs_lt]
    constructor <;> linarith)
  change ∑ i ∈ s, weights u b i ≤ _
  rw [← sum_filter_add_sum_filter_not s f]
  linarith only [a,z]
end
end ModularTime.Mixed
