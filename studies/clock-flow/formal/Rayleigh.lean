import ClockFlow.Boundary

/-! A sharp lower bound on the inverse gap. Use reciprocal position
probabilities as the metric on the closed edges. -/
noncomputable section
namespace ClockFlow.Scale
open Complex
open scoped ComplexConjugate Real
variable {u : List ℂ} {l w : List ℝ} {c k : ℝ}

def flip (u : List ℂ) := u.map (fun z => conj z)
def scaled (c : ℝ) (w : List ℝ) := w.map (c*·)

theorem flip_sum (u : List ℂ) : (flip u).sum = conj u.sum := by
  induction u with
  | nil => simp [flip]
  | cons z u ih => simp only [flip,List.map_cons,List.sum_cons,map_add] at *; rw [ih]

theorem flip_area (u : List ℂ) : area4 (flip u) = -area4 u := by
  induction u with
  | nil => simp [flip,area4]
  | cons z u ih =>
    change area4 (conj z :: flip u) = _
    rw [area4,ih,flip_sum,area4,← map_mul,conj_im]
    ring

theorem flip_squares (u : List ℂ) : squares (flip u) = squares u := by
  simp [flip,squares,Function.comp_def]

theorem flip_live (h : Live u) : Live (flip u) := by
  obtain ⟨z,m,n⟩ := h
  exact ⟨_,List.mem_map_of_mem (f := fun x : ℂ => conj x) m,by simpa using n⟩

theorem dot_scale (c : ℝ) (w x : List ℝ) : dot (scaled c w) x = c * dot w x := by
  induction w generalizing x with
  | nil => simp [scaled,dot]
  | cons a w ih =>
    cases x with
    | nil => simp [scaled,dot]
    | cons b x =>
      change c*a*b + dot (scaled c w) x = c*(a*b+dot w x)
      rw [ih]; ring

theorem metric_pos (p : ∀ a ∈ w, 0 < a) (len : u.length = w.length)
    (h : Live u) : 0 < dot w (squares u) := by
  induction w generalizing u with
  | nil => simp [Live,List.length_eq_zero_iff.mp len] at h
  | cons a w ih =>
    cases u with
    | nil => simp at len
    | cons z u =>
      have k := p a (by simp)
      have b : ∀ t ∈ w, 0 < t := fun t m => p _ (List.mem_cons_of_mem _ m)
      have e := Nat.succ.inj len
      change 0 < a * normSq z + dot w (squares u)
      by_cases m : Live u
      · exact add_pos_of_nonneg_of_pos (mul_nonneg k.le (normSq_nonneg _)) (ih b e m)
      have eq : dot w (squares u) = 0 := by
        have A := dead m w e
        have B := dead m (scaled 0 w) (by simpa [scaled] using e)
        unfold form at A B
        rw [dot_scale] at B
        linarith
      have n : z ≠ 0 := by
        obtain ⟨v,d,f⟩ := h
        rcases List.mem_cons.mp d with rfl|d
        · exact f
        exact False.elim (m ⟨v,d,f⟩)
      rw [eq,add_zero]
      exact mul_pos k (normSq_pos.mpr n)

/-- In dimensionless units, k bounds the norm of the inverse on
the subspace orthogonal to the bare mode. -/
def Radius (l w : List ℝ) (k : ℝ) :=
  ∀ u : List ℂ, u.length = w.length → u.sum = 0 → |form l u| ≤ k * dot w (squares u)

theorem boundary_ray (a : budget (scaled c w) = π) :
    ∃ u, u.length = w.length ∧ u.sum = 0 ∧ Live u ∧
    area4 u = c * dot w (squares u) := by
  obtain ⟨u,b,d,_,e,f⟩ := (boundary (by norm_num : (0:ℝ)<1) _ a).2
  exact ⟨u,by simpa [scaled] using b,d,f,by rw [form,dot_scale] at e; linarith⟩

theorem gap_limits (p : ∀ a ∈ w, 0 < a) (a : budget (scaled c w) = π)
    (len : l.length = w.length) (h : Radius l w k) :
    c ≤ k ∧ (Ground l → 2*c < k) := by
  obtain ⟨u,b,d,e,f⟩ := boundary_ray a
  have m := metric_pos p b e
  have r := (abs_le.mp (h u b d)).1
  have q := (abs_le.mp (h (flip u) (by simpa [flip] using b) (by rw [flip_sum,d,map_zero]))).2
  rw [form,flip_area,flip_squares] at q
  rw [form] at r
  constructor
  · apply le_of_mul_le_mul_right _ m
    linarith
  intro g
  have j := g _ (b.trans len.symm) d e
  unfold form at j
  apply lt_of_mul_lt_mul_right _ m.le
  linarith

theorem bound_area (a : budget (scaled c w) = π) (b : u.length = w.length) (d : u.sum = 0) :
    |area4 u| ≤ c * dot w (squares u) := by
  have s := (boundary (by norm_num : (0:ℝ)<1) _ a).1
  have q := s u (by simpa [scaled] using b) d
  have r := s (flip u) (by simpa [flip,scaled] using b) (by rw [flip_sum,d,map_zero])
  rw [form,flip_area,flip_squares,dot_scale] at r
  rw [form,dot_scale] at q
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem centered_bound (a : budget (scaled c w) = π) : Radius (scaled 0 w) w c := by
  intro u b d
  rw [form,dot_scale,zero_mul,zero_sub,abs_neg]
  exact bound_area a b d

theorem ground_bound (p : ∀ a ∈ w, 0 < a) (a : budget (scaled c w) = π)
    {ε : ℝ} (he : 0 < ε) :
    Ground (scaled (c+ε) w) ∧ Radius (scaled (c+ε) w) w (2*c+ε) := by
  have g : Ground (scaled (c+ε) w) := by
    intro u b d e
    have z : u.length = w.length := by simpa [scaled] using b
    rw [form,dot_scale]
    linarith [(abs_le.mp (bound_area a z d)).2,mul_pos he (metric_pos p z e)]
  refine ⟨g,?_⟩
  intro u b d
  rw [abs_of_nonneg (g.stable _ (by simpa [scaled] using b) d),form,dot_scale]
  linarith [(abs_le.mp (bound_area a b d)).1]

end ClockFlow.Scale
