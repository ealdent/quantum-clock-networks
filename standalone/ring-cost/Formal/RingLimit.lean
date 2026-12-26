import Formal.RingRows

/-!
A uniform penalty on a compact set of *individual* measurement rows.
There is no compactness assumption on the set of protocols, no extraction
of a limiting protocol and no division by a small probability.
-/
noncomputable section
namespace RingLimit
open RingRows RingTensor

/-- Continuous comparison on a zero set, with arbitrary fixed slack.
Only nonnegativity on S is required. -/
theorem penalty {X : Type*} [TopologicalSpace X] {S : Set X} (compact : IsCompact S)
    {r d : X → ℝ} (cr : Continuous r) (cd : Continuous d)
    (pos : ∀ x ∈ S, 0 ≤ d x) (zeros : ∀ x ∈ S, d x = 0 → r x ≤ 0)
    {ε : ℝ} (eps : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, r x ≤ ε + C * d x := by
  let U (n : ℕ) := {x : X | r x < ε + n * max 0 (d x)}
  have op (n : ℕ) : IsOpen (U n) :=
    isOpen_lt cr (continuous_const.add (continuous_const.mul (continuous_const.max cd)))
  have mono : Monotone U := by
    intro i j ij x h
    change r x < ε + i * max 0 (d x) at h
    change r x < ε + j * max 0 (d x)
    exact h.trans_le (by gcongr)
  have cover : S ⊆ ⋃ n, U n := by
    intro x hx
    apply Set.mem_iUnion.mpr
    rcases (pos x hx).eq_or_lt with h | h
    · exact ⟨0, (zeros x hx h.symm).trans_lt (by simpa using eps)⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ((r x - ε) / d x)
    refine ⟨n, ?_⟩
    change r x < ε + n * max 0 (d x)
    rw [max_eq_right h.le]
    linarith only [(div_lt_iff₀ h).mp hn]
  obtain ⟨n, hn⟩ := compact.elim_directed_cover U op cover mono.directed_le
  refine ⟨n, by positivity, ?_⟩
  intro x hx
  have h : r x < ε + n * max 0 (d x) := hn hx
  rw [max_eq_right (pos x hx)] at h
  exact h.le

/-- Only fourteen calibrated words are needed after the forest reduction. -/
def defect (m : Mode) (v : Row) : ℝ :=
  ∑ z ∈ middle, ‖amp m v z.1 z.2 - center (amp m v)‖^2

theorem defect_nonneg (m : Mode) (v : Row) : 0 ≤ defect m v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem flat_of_sum {I : Type*} (s : Finset I) (f : I → ℂ) (c : ℂ)
    (h : ∑ z ∈ s, ‖f z - c‖^2 = 0) (z : I) (hz : z ∈ s) : f z = c := by
  have e := (Finset.sum_eq_zero_iff_of_nonneg (s := s)
    (f := fun z => ‖f z - c‖^2) (fun _ _ => sq_nonneg _)).mp h z hz
  simpa [sub_eq_zero] using e

theorem calibrated {m : Mode} {v : Row} (h : defect m v = 0) :
    Flat (amp m v) (center (amp m v)) :=
  fun x y o => flat_of_sum middle (fun z => amp m v z.1 z.2) (center (amp m v))
    h (x,y) (mem_middle.mpr o)

def q (m : Mode) (E : Tests) := E (ref m) (ref m)
def gain (m : Mode) (E : Tests) :=
  (E left left + E right right)/2 - (3/4)*q m E

def charge (m : Mode) (E : Tests) (z : Cell) :=
  E z (ref m) + E (ref m) z - 2*q m E

def excess (m : Mode) (E : Tests) := ∑ z ∈ middle, charge m E z
def scatter (m : Mode) (E : Tests) := ∑ z ∈ middle, |E z (ref m) - q m E|

theorem same_weight {m : Mode} {v : Row} (flat : Flat (amp m v) (center (amp m v)))
    {z : Cell} (hz : z ∈ middle) :
    leaf m v z z = ‖center (amp m v)‖^2 := by
  rw [on_code, flat _ _ (mem_middle.mp hz)]

theorem ref_weight {m : Mode} {v : Row} (flat : Flat (amp m v) (center (amp m v))) :
    q m (leaf m v) = ‖center (amp m v)‖^2 :=
  same_weight flat (ref_middle m)

theorem leaf_nonneg (m : Mode) (v : Row) (z w : Cell) : 0 ≤ leaf m v z w := by
  unfold leaf tests power
  positivity

/-- At perfect calibration the swapped probabilities have product q².
The equality case of AM–GM works also when q vanishes. -/
theorem charge_square {m : Mode} {v : Row} (zero : defect m v = 0)
    {z : Cell} (hz : z ∈ middle) :
    (leaf m v z (ref m) + leaf m v (ref m) z)^2 =
      (2*q m (leaf m v))^2 + (leaf m v z (ref m) - leaf m v (ref m) z)^2 := by
  have eq : leaf m v z (ref m) * leaf m v (ref m) z = (q m (leaf m v))^2 := by
    change tests m (power (raw m v.1)) (power v.2.1) (power v.2.2) z (ref m) *
      tests m (power (raw m v.1)) (power v.2.1) (power v.2.2) (ref m) z = _
    rw [swap, pow_two]
    change leaf m v z z * q m (leaf m v) = _
    rw [same_weight (calibrated zero) hz, ← ref_weight (calibrated zero)]
  linear_combination 4 * eq

theorem charge_nonneg {m : Mode} {v : Row} (zero : defect m v = 0)
    (z : Cell) (hz : z ∈ middle) : 0 ≤ charge m (leaf m v) z := by
  unfold charge
  have s := add_nonneg (leaf_nonneg m v z (ref m)) (leaf_nonneg m v (ref m) z)
  nlinarith only [s, charge_square zero hz,
    sq_nonneg (leaf m v z (ref m) - leaf m v (ref m) z), sq_nonneg (2*q m (leaf m v))]

theorem excess_nonneg {m : Mode} {v : Row} (zero : defect m v = 0) :
    0 ≤ excess m (leaf m v) := Finset.sum_nonneg (charge_nonneg zero)

theorem scatter_zero {m : Mode} {v : Row} (zero : defect m v = 0)
    (eq : excess m (leaf m v) = 0) : scatter m (leaf m v) = 0 := by
  apply Finset.sum_eq_zero
  intro z hz
  have same := (Finset.sum_eq_zero_iff_of_nonneg (charge_nonneg zero)).mp eq z hz
  have d := charge_square zero hz
  unfold charge at same
  rw [sub_eq_zero.mp same, left_eq_add] at d
  have e := sq_eq_zero_iff.mp d
  exact abs_eq_zero.mpr (by linarith only [same, e])

/-- Dark rows have equal corner probabilities. Regular rows have
negative gain. This replaces an estimate on the frequency of dark rows. -/
theorem split {m : Mode} {v : Row} (zero : defect m v = 0) :
    (q m (leaf m v) = 0 ∧ leaf m v left left = leaf m v right right) ∨
      gain m (leaf m v) ≤ 0 := by
  have flat := calibrated zero
  have total := center_sum (amp m v)
  by_cases z : center (amp m v) = 0
  · left
    rw [ref_weight flat, z, on_code, on_code]
    rw [z, mul_zero] at total
    change _ ∧ ‖amp m v 0 0‖^2 = ‖amp m v 3 3‖^2
    rw [eq_neg_of_add_eq_zero_left total, norm_neg, norm_zero]
    norm_num
  right
  have mass := regular_mass total (corner m v z flat total)
  unfold gain
  rw [ref_weight flat, on_code, on_code]
  change (‖amp m v 0 0‖^2 + ‖amp m v 3 3‖^2)/2 - _ ≤ 0
  rw [mass]
  linarith only [mul_le_mul_of_nonneg_right regular_strict.le (sq_nonneg ‖center (amp m v)‖)]

/-- Upper envelope used at leaves. Its last term vanishes for q ≥ λ. -/
def envelope (m : Mode) (lam τ : ℝ) (E : Tests) :=
  min (min (E left left) (E right right))
    (min (1 - scatter m E / τ) (max 0 (1 - q m E / lam)))

def allowed (m : Mode) : Set Row :=
  Metric.closedBall 0 1 ∩ ({v | leaf m v left left ≤ 1} ∩ {v | leaf m v right right ≤ 1})

theorem at_zero {m : Mode} {v : Row} (hv : v ∈ allowed m)
    (zero : defect m v = 0) (eq : excess m (leaf m v) = 0) (lam τ : ℝ) :
    gain m (leaf m v) ≤ envelope m lam τ (leaf m v) := by
  unfold envelope
  rw [scatter_zero zero eq, zero_div, sub_zero]
  rcases split zero with ⟨a,b⟩ | r
  · unfold gain
    rw [a, zero_div, sub_zero, b]
    have k : leaf m v right right ≤ 1 := hv.2.2
    exact le_min (le_min (by linarith) (by linarith))
      (le_min (by linarith) (le_trans (by linarith) (le_max_right _ _)))
  · exact le_min (le_min (r.trans (leaf_nonneg _ _ _ _)) (r.trans (leaf_nonneg _ _ _ _)))
      (le_min (r.trans zero_le_one) (r.trans (le_max_left _ _)))

@[fun_prop] theorem continuous_amp (m : Mode) (x y : Four) :
    Continuous fun v : Row => amp m v x y := by
  cases m <;> unfold amp raw <;> simp only [dot, bil] <;> fun_prop

@[fun_prop] theorem continuous_leaf (m : Mode) (z w : Cell) :
    Continuous fun v : Row => leaf m v z w := by
  cases m <;> unfold leaf tests power raw <;> simp only [dot, bil] <;> fun_prop

theorem allowed_compact (m : Mode) : IsCompact (allowed m) :=
  (isCompact_closedBall _ _).inter_right
    ((isClosed_le (continuous_leaf m left left) continuous_const).inter
      (isClosed_le (continuous_leaf m right right) continuous_const))

@[fun_prop] theorem continuous_defect (m : Mode) : Continuous (defect m) := by
  unfold defect center
  fun_prop

@[fun_prop] theorem continuous_excess (m : Mode) :
    Continuous fun v : Row => excess m (leaf m v) := by
  unfold excess charge q
  fun_prop

def need (m : Mode) (lam τ : ℝ) (v : Row) :=
  gain m (leaf m v) - envelope m lam τ (leaf m v)

theorem continuous_need (m : Mode) (lam τ : ℝ) : Continuous (need m lam τ) := by
  unfold need gain envelope scatter q
  fun_prop

/-- First pay for the swap discrepancy on the calibrated set. Then
pay for imperfect calibration. Both coefficients precede the quantifier
over protocols, regardless of their depth or outcome count. -/
theorem uniform_leaf (m : Mode) (lam τ : ℝ) {η : ℝ} (pos : 0 < η) :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ v ∈ allowed m,
    gain m (leaf m v) - η - K * excess m (leaf m v) - C * defect m v ≤
      envelope m lam τ (leaf m v) := by
  have sub := (allowed_compact m).inter_right
    (isClosed_eq (continuous_defect m) (continuous_const (y := (0:ℝ))))
  have eps : 0 < η/2 := half_pos pos
  obtain ⟨K, hk, bound⟩ := penalty sub (continuous_need m lam τ) (continuous_excess m)
    (fun _ hv => excess_nonneg hv.2)
    (fun _ hv eq => sub_nonpos.mpr (at_zero hv.1 hv.2 eq lam τ)) eps
  let r (v : Row) := need m lam τ v - (η/2 + K * excess m (leaf m v))
  have cr : Continuous r := (continuous_need m lam τ).sub
    (continuous_const.add (continuous_const.mul (continuous_excess m)))
  obtain ⟨C, hc, final⟩ := penalty (allowed_compact m) cr (continuous_defect m)
    (fun v _ => defect_nonneg m v)
    (fun v hv zero => sub_nonpos.mpr (bound v ⟨hv,zero⟩)) eps
  refine ⟨K, C, hk, hc, ?_⟩
  intro v hv
  have result := final v hv
  unfold r need at result
  linarith only [result]

end RingLimit
