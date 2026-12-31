import DiffJetSymbol

/-! # The eight-derivative isomorphism in weighted coefficient spaces -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

namespace Three
open TorusSpace

def weight (k : Frequency) : ℝ := 1 + ∑ i, (k i : ℝ)^2

theorem weight_pos (k : Frequency) : 0 < weight k :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => sq_nonneg _)

theorem multiplier_upper (k : Frequency) : multiplier k ≤ 3 * weight k ^ 4 := by
  by_cases hk : k = 0
  · subst k
    norm_num [multiplier,weight]
  rw [multiplier,if_neg hk,symbol]
  have e (j : Fin 3) : (k j : ℝ)^2 ≤ weight k := by
    unfold weight
    exact le_trans (single_le_sum (f := fun i => (k i : ℝ)^2)
      (fun i _ => sq_nonneg _) (mem_univ j)) (le_add_of_nonneg_left zero_le_one)
  calc
    _ ≤ ∑ _ : Fin 3, weight k ^ 4 := sum_le_sum fun i _ => by
      rw [show (k i : ℝ)^8 = ((k i : ℝ)^2)^4 from (pow_mul _ 2 4)]
      exact pow_le_pow_left₀ (sq_nonneg _) (e i) _
    _ = _ := by simp

theorem multiplier_lower (k : Frequency) : weight k ^ 4 ≤ 256 * multiplier k := by
  by_cases hk : k = 0
  · subst k
    norm_num [multiplier,weight]
  rw [multiplier,if_neg hk,symbol]
  obtain ⟨j,hj⟩ := has_frequency hk
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => (k i : ℝ)^2) univ_nonempty
  have h₁ : 1 ≤ (k j : ℝ)^2 := by
    rw [one_le_sq_iff_one_le_abs]
    have e : k j ≠ 0 := by exact_mod_cast hj
    exact_mod_cast Int.one_le_abs e
  have h : weight k ≤ 4 * (k i : ℝ)^2 := by
    unfold weight
    have e : ∑ l, (k l : ℝ)^2 ≤ ∑ _ : Fin 3, (k i : ℝ)^2 := sum_le_sum hi
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at e
    linarith [h₁.trans (hi j (mem_univ _))]
  calc
    _ ≤ (4 * (k i : ℝ)^2)^4 := pow_le_pow_left₀ (weight_pos k).le h _
    _ = 256 * (k i : ℝ)^8 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun l => (k l : ℝ)^8) (fun _ _ => by positivity)
        (mem_univ i)) (by norm_num)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def amplitude (s : ℕ) (a : Frequency → V) (k : Frequency) : ℝ := weight k ^ s * ‖a k‖^2

def HasOrder (s : ℕ) (a : Frequency → V) := Summable (amplitude s a)

def diagonal (a : Frequency → V) : Frequency → V := fun k => multiplier k • a k

def undiagonal (a : Frequency → V) : Frequency → V := fun k => (multiplier k)⁻¹ • a k

theorem diagonal_left (a : Frequency → V) : undiagonal (diagonal a) = a := by
  funext k
  rw [undiagonal,diagonal,smul_smul,inv_mul_cancel₀ (multiplier_pos k).ne',one_smul]

theorem diagonal_right (a : Frequency → V) : diagonal (undiagonal a) = a := by
  funext k
  rw [diagonal,undiagonal,smul_smul,mul_inv_cancel₀ (multiplier_pos k).ne',one_smul]

omit [NormedSpace ℝ V] in
theorem amplitude_nonneg (s : ℕ) (a : Frequency → V) (k : Frequency) : 0 ≤ amplitude s a k :=
  mul_nonneg (pow_nonneg (weight_pos k).le _) (sq_nonneg _)

theorem amplitude_bounds (s : ℕ) (a : Frequency → V) (k : Frequency) :
    amplitude s (diagonal a) k ≤ 9 * amplitude (s+8) a k ∧
    amplitude (s+8) a k ≤ 65536 * amplitude s (diagonal a) k := by
  have p := (multiplier_pos k).le
  have q := (weight_pos k).le
  have h := mul_nonneg (pow_nonneg q s) (sq_nonneg ‖a k‖)
  simp only [amplitude,diagonal,norm_smul,Real.norm_eq_abs,abs_of_nonneg p,pow_add]
  constructor
  · have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p (multiplier_upper k) 2) h
    linarith
  · have e := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (pow_nonneg q 4) (multiplier_lower k) 2) h
    linarith

theorem diagonal_iff (s : ℕ) (a : Frequency → V) :
    HasOrder s (diagonal a) ↔ HasOrder (s+8) a :=
  ⟨fun h => Summable.of_nonneg_of_le (amplitude_nonneg _ _)
      (fun k => (amplitude_bounds s a k).2) (h.mul_left 65536),
   fun h => Summable.of_nonneg_of_le (amplitude_nonneg _ _)
      (fun k => (amplitude_bounds s a k).1) (h.mul_left 9)⟩

theorem diagonal_bounds {s : ℕ} {a : Frequency → V} (ha : HasOrder (s+8) a) :
    (∑' k, amplitude s (diagonal a) k) ≤ 9 * ∑' k, amplitude (s+8) a k ∧
    (∑' k, amplitude (s+8) a k) ≤ 65536 * ∑' k, amplitude s (diagonal a) k := by
  have hd := (diagonal_iff s a).mpr ha
  rw [← tsum_mul_left,← tsum_mul_left]
  exact ⟨hd.tsum_le_tsum (fun k => (amplitude_bounds s a k).1) (ha.mul_left 9),
    ha.tsum_le_tsum (fun k => (amplitude_bounds s a k).2) (hd.mul_left 65536)⟩

/-- Equivalence of sequence spaces. The estimates in diagonal_bounds bound both maps. -/
def coefficientEquiv (s : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    {a : Frequency → V // HasOrder (s+8) a} ≃ {b : Frequency → V // HasOrder s b} where
  toFun a := ⟨diagonal a.1,(diagonal_iff s a.1).mpr a.2⟩
  invFun b := ⟨undiagonal b.1,(diagonal_iff s _).mp (by rw [diagonal_right]; exact b.2)⟩
  left_inv a := Subtype.ext (diagonal_left a.1)
  right_inv b := Subtype.ext (diagonal_right b.1)

#print axioms multiplier_upper
#print axioms multiplier_lower
#print axioms amplitude_bounds
#print axioms diagonal_iff
#print axioms diagonal_bounds
#print axioms coefficientEquiv
end Three
end ADM.DiffJet
