import ClockFlow.Energy

/-! End-to-end criterion starting at the grounded Hermitian matrix A,
with the scale b and listing obtained from the scalar tests. -/
noncomputable section
namespace ClockFlow.Scale
open Complex Finset
open scoped ComplexConjugate Real
variable {P : Type*} [DecidableEq P] {l : List P} {b : ℝ} {A L : Matrix P P ℂ}

theorem place (nd : l.Nodup) (u : List ℂ) (e : u.length = l.length) :
    ∃ z : P → ℂ, l.map z = u := by
  induction l generalizing u with
  | nil => exact ⟨0,by simp [List.length_eq_zero_iff.mp e]⟩
  | cons i l ih =>
    cases u with
    | nil => simp at e
    | cons a u =>
      obtain ⟨n,t⟩ := List.nodup_cons.mp nd
      obtain ⟨z,rfl⟩ := ih t u (Nat.succ.inj e)
      refine ⟨Function.update z i a,?_⟩
      rw [List.map_cons,Function.update_self]
      congr 1
      apply List.map_congr_left
      intro j m
      exact Function.update_of_ne (show j ≠ i from fun h => n (h ▸ m)) _ _

omit [DecidableEq P] in
theorem live_close (all : ∀ i, i ∈ l) (z : P → ℂ) : Live (close l z) ↔ z ≠ 0 := by
  constructor
  · rintro ⟨a,m,ne⟩ h
    subst z
    have e : (l.map (0 : P → ℂ)).sum = 0 := by
      clear m all
      induction l <;> simp_all
    simp [close,e,ne,Ne.symm ne] at m
  intro nz
  have j : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  obtain ⟨i,a⟩ := j
  exact ⟨z i,List.mem_cons_of_mem _ (List.mem_map_of_mem (all i)),a⟩

variable [Fintype P]

def Positive (A : Matrix P P ℂ) := ∀ z : P → ℂ, z ≠ 0 → 0 < quadratic A z

theorem inverse_positive (h : A*L = 1) (p : Positive A) : Positive L := by
  intro z nz
  have a : act A (act L z) = z := by rw [← act_mul,h,act_id]
  have n : act L z ≠ 0 := by
    intro e
    rw [e] at a
    exact nz (a.symm.trans (by ext; simp [act]))
  have q := p _ n
  unfold quadratic at q ⊢
  rw [a,re_sum] at q
  rw [re_sum]
  apply q.trans_eq
  apply sum_congr rfl
  intro i _
  simp only [mul_re,conj_re,conj_im]
  ring

theorem ground_calibration {d : P → ℝ} {t : ℝ} (pb : 0 < b)
    (h : A*L = 1) (j : L*A = 1)
    (line : Line (recenter L (fun i => ↑(b*d i)) ↑(b*t)) (I*b) l) :
    Positive A ↔ turn t + ∑ i, turn (d i) < π := by
  have f : budget (t::l.map d) = turn t + ∑ i, turn (d i) := by
    rw [budget_cons,budget,List.map_map,full_sum line.nodup line.covers]
    rfl
  rw [← f,← ground_angle]
  constructor
  · intro a u len sum live
    cases u with
    | nil => simp at len
    | cons x u =>
      obtain ⟨z,rfl⟩ := place line.nodup u (by simpa using len)
      rw [List.sum_cons] at sum
      rw [eq_neg_of_add_eq_zero_left sum] at live ⊢
      have q := inverse_positive h a z ((live_close line.covers _).mp live)
      rw [inverse_form line] at q
      exact pos_of_mul_pos_right q pb.le
  intro g
  apply inverse_positive j
  intro z nz
  rw [inverse_form line]
  exact mul_pos pb (g _ (by simp [close]) (by simp [close]) ((live_close line.covers _).mpr nz))

end ClockFlow.Scale
