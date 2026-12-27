import Frontiers.clock_record_time.extensions.Archive

/-! A six-entry common source that realizes the upper quadrant of the
tradeoff disk. The states in one block are X eigenstates. In the other,
the two independently recorded signs choose Bloch coordinates ±y and ±x. -/
namespace ReaderArchive
open Matrix
open scoped ComplexOrder
noncomputable section

def atom (b : Bool) (c : ℝ) (u : ℂ) : M :=
  (c : ℂ) • Matrix.of fun i j =>
    if i.1 = b ∧ j.1 = b then
      if i.2 = j.2 then 1 else if i.2 = 0 then star u else u
    else 0

def root (b : Bool) (u : ℂ) : Matrix Label (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i.1 = b then
      if i.2 = 0 then (if j = 0 then 1 else 0)
      else if j = 0 then u else (Real.sqrt (1 - Complex.normSq u) : ℂ)
    else 0

theorem atom_pos (b : Bool) {c : ℝ} {u : ℂ} (hc : 0 ≤ c) (hu : Complex.normSq u ≤ 1) :
    (atom b c u).PosSemidef := by
  have sq : ((Real.sqrt (1 - Complex.normSq u) : ℂ)) *
      (Real.sqrt (1 - Complex.normSq u) : ℂ) = (1 - Complex.normSq u : ℝ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hu)]
  have eq : atom b c u = (c:ℂ) • (root b u * (root b u)ᴴ) := by
    unfold atom
    congr 1
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases e : i = b <;> by_cases f : k = b <;> fin_cases j <;> fin_cases l <;>
      simp [root, mul_apply, Fin.sum_univ_two, e, f, Complex.mul_conj, sq]
  rw [eq]
  exact (posSemidef_self_mul_conjTranspose _).smul
    (show (0:ℂ) ≤ c by simpa [Complex.nonneg_iff] using hc)

def pair (x y : ℝ) (s t : Fin 2) : ℂ :=
  ((sign t * y : ℝ) : ℂ) + ((sign s * x : ℝ) : ℂ) * Complex.I

theorem pair_sq (x y : ℝ) (s t : Fin 2) : Complex.normSq (pair x y s t) = x^2 + y^2 := by
  fin_cases s <;> fin_cases t <;>
    simp [pair, sign, Complex.normSq_apply] <;> ring

abbrev Six := (Fin 2) ⊕ (Fin 2 × Fin 2)

def six (x y : ℝ) : Six → M
  | .inl s => atom false (1/8) (sign s)
  | .inr (s,t) => atom true (1/16) (pair x y s t)

def reports (a : Bool) : Six → Label
  | .inl s => (false,s)
  | .inr (s,t) => (true,if a then s else t)

theorem six_pos {x y : ℝ} (d : x^2 + y^2 ≤ 1) (k : Six) : (six x y k).PosSemidef := by
  rcases k with s | ⟨s,t⟩
  · apply atom_pos _ (by norm_num)
    fin_cases s <;> norm_num [sign]
  · exact atom_pos _ (by norm_num) ((pair_sq _ _ _ _).le.trans d)

set_option maxHeartbeats 1200000 in
theorem six_archive {x y : ℝ} (d : x^2 + y^2 ≤ 1) : Archive (six x y) := by
  refine ⟨six_pos d,?_⟩
  ext ⟨a,i⟩ ⟨b,j⟩
  cases a <;> cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, six, atom,
      pair, sign, Matrix.one_apply] <;> ring

theorem return_common (x y : ℝ) (a : Bool) (s : Fin 2) (d : x^2 + y^2 ≤ 1) :
    reward (six x y (.inl s)) a (reports a (.inl s)) = 1/4 := by
  rw [reports, reward_identity (six_pos d _)]
  fin_cases s <;> norm_num [six, atom, sign, bias, mass, z]

theorem return_pair (x y : ℝ) (a : Bool) (s t : Fin 2) (d : x^2 + y^2 ≤ 1) :
    reward (six x y (.inr (s,t))) a (reports a (.inr (s,t))) =
      (1 + if a then x else y) / 16 := by
  rw [reports, reward_identity (six_pos d _)]
  cases a <;> fin_cases s <;> fin_cases t <;>
    norm_num [six, atom, sign, bias, mass, z, pair] <;> ring

theorem six_scores {x y : ℝ} (d : x^2 + y^2 ≤ 1) (a : Bool) :
    score (six x y) a (reports a) = (3 + if a then x else y) / 4 := by
  simp only [score, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
    return_common x y a _ d, return_pair x y a _ _ d]
  ring

/-- The clipped disk describes the exact downward closure, including
targets below the shared baseline. -/
theorem achievable (F G : ℝ) :
    (∃ ρ : Six → M, Archive ρ ∧ F ≤ score ρ true (reports true) ∧
      G ≤ score ρ false (reports false)) ↔ max (4 * F - 3) 0 ^ 2 + max (4 * G - 3) 0 ^ 2 ≤ 1 := by
  constructor
  · rintro ⟨ρ,h,hF,hG⟩
    have mono (x y : ℝ) (le : x ≤ y) : max (4*x-3) 0 ^ 2 ≤ max (4*y-3) 0 ^ 2 :=
      pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) _
    exact (add_le_add (mono _ _ hF) (mono _ _ hG)).trans (frontier h _ _)
  · intro d
    refine ⟨_, six_archive d, ?_, ?_⟩ <;> rw [six_scores d] <;> simp only [↓reduceIte, Bool.false_eq_true]
    · linarith [le_max_left (4*F-3) 0]
    · linarith [le_max_left (4*G-3) 0]

theorem best_equal :
    ∃ ρ : Six → M, Archive ρ ∧ ∀ a, score ρ a (reports a) = (6+Real.sqrt 2)/8 := by
  have d : (Real.sqrt 2/2)^2 + (Real.sqrt 2/2)^2 ≤ 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨_, six_archive d, fun a => ?_⟩
  rw [six_scores d, ite_self]
  ring
end
end ReaderArchive
