import ClockFlow.Ceiling

/-! Explicit competitors realizing both terms of the optimal threshold.
The initial linear order breaks ties only within each block. -/
noncomputable section
namespace ClockFlow.Envelope
open Finset Real
variable {P : Type*}

section
variable [LinearOrder P]

def beats (f : P → ℕ) (i j : P) :=
  (f i = f j ∧ i < j) ∨ (f i < f j ∧ ¬(f i = 0 ∧ f j = 2)) ∨ (f i = 2 ∧ f j = 0)

open Classical in
def model (f : P → ℕ) : Matrix P P ℝ :=
  Matrix.of fun i j => if i=j then 0 else if beats f i j then 1 else -1

theorem model_signs (f : P → ℕ) : Census.Signs (model f) := by
  constructor
  · intro i; simp [model]
  · intro i j
    by_cases ij : i=j
    · simp [model,ij]
    have flip : beats f i j ↔ ¬beats f j i := by
      rcases lt_or_gt_of_ne ij with lt|lt
      · simp [beats,lt,lt_asymm lt]
        omega
      simp [beats,lt,lt_asymm lt]
      omega
    simp only [model,Matrix.of_apply,if_neg ij,if_neg (Ne.symm ij)]
    by_cases w : beats f j i
    · rw [if_neg (fun v => (flip.mp v) w),if_pos w]
    rw [if_pos (flip.mpr w),if_neg w,neg_neg]
  · intro i j ne
    simp only [model,Matrix.of_apply,if_neg ne]
    split <;> simp

theorem model_wins {f : P → ℕ} {i j : P} (h : beats f i j) : model f i j = 1 := by
  have ne : i ≠ j := by
    rintro rfl
    simp [beats] at h
    omega
  simp [model,h,ne]

theorem constant_transfer {f : P → ℕ} {r : P → ℝ} {A : Finset P} {n}
    (h : ∀ i ∈ A, f i = n) : OrderedTransfer r (model f) A :=
  transfers_of_order (model_signs f) A fun i hi j hj lt =>
    model_wins (Or.inl ⟨(h i hi).trans (h j hj).symm,lt⟩)

end

variable [Fintype P] {r : P → ℝ}

def Realizes (r : P → ℝ) (q : ℝ) :=
  ∃ S : Matrix P P ℝ, ∃ x, Census.Signs S ∧ Cyclic S ∧ Responds r S x ∧ reading r x = q

theorem example_blocks [LinearOrder P] (h : Budget r) {i j : P} (ne : i ≠ j) {C : Finset P}
    (ci : i ∉ C) (cj : j ∉ C) (nc : C.Nonempty) :
    Realizes r (score (angle r univ) (arctan (r i)) (arctan (r j)) (angle r C)) := by
  let f := fun k => if k=i then 0 else if k=j then 1 else if k ∈ C then 2 else (3 : ℕ)
  let R := (({i} ∪ {j} ∪ C) : Finset P)ᶜ
  have eq : ∅ ∪ ({i} ∪ {j} ∪ C) ∪ R = univ := by rw [empty_union]; exact union_compl _
  have fi : f i = 0 := by simp [f]
  have fj : f j = 1 := by simp [f,ne.symm]
  have fc : ∀ k ∈ C, f k = 2 := by
    intro k hk
    have a : k ≠ i := by rintro rfl; contradiction
    have b : k ≠ j := by rintro rfl; contradiction
    simp [f,a,b,hk]
  have fr : ∀ k ∈ R, f k = 3 := by
    intro k hk
    simp only [R,mem_compl,mem_union,mem_singleton,not_or] at hk
    simp [f,hk]
  have s := model_signs f
  have d : Blocks (model f) ∅ {i} {j} C R := by
    constructor
    · simp [Before]
    · intro k hk l hl
      have lt : f k < 3 := by
        simp only [empty_union,mem_union,mem_singleton] at hk
        rcases hk with (rfl|rfl)|e
        · simp [fi]
        · simp [fj]
        · simp [fc k e]
      exact model_wins (Or.inr (Or.inl (by simp [fr l hl,lt])))
    · intro k hk l hl
      rw [mem_singleton.mp hk,mem_singleton.mp hl]
      exact model_wins (by simp [beats,fi,fj])
    · intro k hk l hl
      rw [mem_singleton.mp hk]
      exact model_wins (by simp [beats,fj,fc l hl])
    · intro k hk l hl
      rw [mem_singleton.mp hl]
      exact model_wins (by simp [beats,fi,fc k hk])
  obtain ⟨k,hk⟩ := nc
  have cyc : Cyclic (model f) :=
    ⟨i,j,k,d.ab i (mem_singleton_self i) j (mem_singleton_self j),
      d.bc j (mem_singleton_self j) k hk,d.ca k hk i (mem_singleton_self i)⟩
  obtain ⟨x,hx⟩ := (solvable h.safe s).exists
  refine ⟨model f,x,s,cyc,hx,?_⟩
  have tr := d.result (r := r) s empty_transfer (singleton_transfer s i)
    (singleton_transfer s j) (constant_transfer fc) (constant_transfer fr)
  have sum := d.angle s r
  dsimp only at tr
  rw [eq] at tr sum
  have p : angle r {i} + angle r {j} + angle r C ≤ angle r univ := by
    linarith [angle_nonneg h.pos ∅,angle_nonneg h.pos R]
  have q := transfer_reading hx tr (score_pos (angle_nonneg h.pos _) (angle_nonneg h.pos _)
    (angle_nonneg h.pos _) p h.small)
  simpa only [score,angle,sum_singleton] using q

theorem realizes_ceiling (h : Budget r) {i j k : P} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    Realizes r (ceiling (angle r univ) (arctan (r i)) (arctan (r j)) (arctan (r k))) := by
  letI := LinearOrder.lift' (Fintype.equivFin P) (Fintype.equivFin P).injective
  have a := example_blocks h ij (C := {k}) (by simp [ik]) (by simp [jk]) (singleton_nonempty k)
  have b := example_blocks h ij (C := ({i,j} : Finset P)ᶜ) (by simp) (by simp)
    ⟨k,by simp [ik.symm,jk.symm]⟩
  have e : angle r ({i,j} : Finset P)ᶜ = angle r univ - arctan (r i) - arctan (r j) := by
    have u := sum_compl_add_sum ({i,j} : Finset P) (fun l => arctan (r l))
    rw [sum_insert (by simp [ij] : i ∉ ({j} : Finset P)),sum_singleton] at u
    unfold angle
    linarith
  rw [e] at b
  rw [show angle r {k} = arctan (r k) by simp [angle]] at a
  unfold ceiling
  rcases le_total (score (angle r univ) (arctan (r i)) (arctan (r j)) (arctan (r k)))
      (score (angle r univ) (arctan (r i)) (arctan (r j)) (angle r univ-arctan (r i)-arctan (r j)))
    with q|q
  · rwa [max_eq_right q]
  rwa [max_eq_left q]

end ClockFlow.Envelope
