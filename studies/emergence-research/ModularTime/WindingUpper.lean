import ModularTime.WindingMeasure

noncomputable section
namespace ModularTime.Windings
open Real

open MeasureTheory

def closeSix (μ : Measure ℝ) (t v d ε : ℝ) :=
  entry μ (1/4) = 0 ∧ |entry μ v-C t| ≤ ε ∧ |entry μ (v-1/4)-S t| ≤ ε ∧
    entry μ d = 0 ∧ entry μ (d-1/4) = 0 ∧ |entry μ (v-d)| ≤ ε

private lemma fromDesign {F q v d t e : ℝ} {i j p r : ℤ} (A : Design t F q v d e i j p r) :
    closeSix (atoms F q) t v d (defect e) := by
  obtain ⟨a,b,c,l,m,n⟩ := designRows A
  have g : ∀ x, |x| ≤ 1 → |x*defect e| ≤ defect e := by
    intro x hx
    rw [abs_mul, abs_of_nonneg (smallDefect e).1]
    exact mul_le_of_le_one_left (smallDefect e).1 hx
  have h : ∀ x, |x| ≤ 1 → |x*(1-defect e)-x| ≤ defect e := by
    intro x hx
    rw [show x*(1-defect e)-x = -(x*defect e) by ring,abs_neg]
    exact g x hx
  simp only [closeSix,atomicEntry,a,b,c,l,m,n,true_and]
  exact ⟨h _ (bc _),h _ (bs _),g _ (bc _)⟩

/-- B counts cycles across a window of one quarter time unit.
    All three atoms have strictly positive frequencies at most 4B. -/
theorem approximation {t B : ℝ} {q r : ℤ}
    (pt : 0 ≤ t) (ht : t ≤ 1/4) (pq : 1 ≤ (q:ℝ)) (b : 4*(q:ℝ) ≤ B)
    (pr : 0 ≤ (r:ℝ)) (hr : (r:ℝ) ≤ q) :
    ∃ F v d : ℝ, 0 < F-4*q ∧ F+4*q ≤ 4*B ∧
      0 ≤ v ∧ v ≤ 1/4 ∧ 0 ≤ d ∧ d ≤ 1/4 ∧
      closeSix (atoms F q) t v d (π^2*((r-4*t*q)/B)^2) := by
  let M := ⌊B/(2*q)⌋
  let F : ℝ := 4*M*q+1
  have q0 : 0 < (q:ℝ) := by linarith
  have b0 : 0 < B := by linarith
  have a1 : (M:ℝ)*(2*q) ≤ B :=
    (le_div_iff₀ (by positivity : 0 < 2*(q:ℝ))).mp (Int.floor_le _)
  have a2 : B < ((M:ℝ)+1)*(2*q) :=
    (div_lt_iff₀ (by positivity : 0 < 2*(q:ℝ))).mp (Int.lt_floor_add_one _)
  have m1 : 1 < (M:ℝ) := by nlinarith
  have m0 : 0 < (M:ℝ) := by linarith
  have hF : B ≤ F := by unfold F; linarith
  have F0 := b0.trans_le hF
  have rows := fromDesign (useDesign (t := t) (r := r) q0 m0)
  let v : ℝ := (M*r+t)/F
  let d : ℝ := 1/(8*q)
  let e : ℝ := (r-4*q*t)/F
  have err : defect e ≤ π^2*((r-4*t*q)/B)^2 := by
    refine (smallDefect e).2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rw [← sq_abs,← sq_abs (((r:ℝ)-4*t*q)/B),abs_div,abs_div,abs_of_pos F0,
      abs_of_pos b0,show 4*(q:ℝ)*t = 4*t*q by ring]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (abs_nonneg _) b0 hF) _
  change closeSix (atoms F q) t v d (defect e) at rows
  obtain ⟨z1,z2,z3,z4,z5,z6⟩ := rows
  refine ⟨F,v,d,?_,?_,?_,?_,?_,?_,z1,z2.trans err,z3.trans err,z4,z5,z6.trans err⟩
  · linarith
  · unfold F; linarith
  · unfold v; positivity
  · unfold v
    rw [div_le_iff₀ F0]; unfold F
    linarith [mul_le_mul_of_nonneg_left hr m0.le]
  · unfold d; positivity
  · unfold d
    rw [div_le_iff₀ (by positivity : 0 < 8*(q:ℝ))]; linarith

end ModularTime.Windings

