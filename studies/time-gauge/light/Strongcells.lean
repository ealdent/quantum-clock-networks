import Handclock
import Weaklight

/- **Most answers belong to light of a fixed strength.** The cells of `Cells` have neighbouring numbers of quanta. In the solutions of `Weaklight` the two waves have many quanta at the same time. So with a chance of at least one fourth the answer is a cell in which the slow wave is not weak and no wave is too strong (`strong_cell`, `often_strong`). And with good cuts between the cells the rest of the equation is small (`small_rest`). -/
namespace Strongcells
open ContinuousLinearMap Cells Cellrest Goodcuts Cutpoints
open Geomcount (least most)
open Newround Twohands

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The frequencies: the slow wave has `f₀`, the fast wave has `q f₀`. -/
noncomputable def tones (f₀ : ℝ) (q : ℕ) (k : Bool) : ℝ := Twohands.rate q k * f₀

theorem tones_ge {f₀ : ℝ} (f0 : 0 < f₀) {q : ℕ} (q0 : 0 < q) (k : Bool) : f₀ ≤ tones f₀ q k := by
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast q0
  cases k
  · simp [tones, Twohands.rate]
  · simp only [tones, Twohands.rate, if_true]
    nlinarith

/-- The strength of a wave with `c` quanta. -/
theorem strength {l : ℝ} (l0 : 0 < l) (r : ℝ) (c : ℕ) : |2 * (l * r * √(c : ℝ))| = 2 * |r| * √(l ^ 2 * c) := by
  rw [Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq l0.le, abs_mul, abs_mul, abs_mul, abs_of_pos l0, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (two_pos : (0 : ℝ) < 2)]
  ring

/-- **A cell with many quanta of both waves gives classical waves of allowed strength**, for every mark. -/
theorem strong_cell {f₀ : ℝ} (f0 : 0 < f₀) {q : ℕ} (q0 : 0 < q) {l : ℝ} (l0 : 0 < l) (ρ : Bool → ℝ) {J : ℕ} (J0 : 0 < J) (small : l ^ 2 * (2 * J) ≤ 1 / (64 * f₀)) {c : Bool → ℕ} {n : Bool →₀ ℕ} (hn : n ∈ box J c)
    (many : n ∈ Geomcount.range (least (tones f₀ q) (1 / l ^ 2) (8 / (1 / 2))) (most (tones f₀ q) (1 / l ^ 2) (8 / (1 / 2)))) :
    ∀ a < 2 * J, waves (fun k => l * ρ k) J c a ∈ Allowed (2 * |ρ false| * √(1 / (64 * f₀))) (2 * (|ρ false| + |ρ true|) * √(Real.log 32 / f₀)) := by
  have l2 : 0 < l ^ 2 := by positivity
  have L0 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have high : ∀ k, l ^ 2 * c k ≤ Real.log 32 / f₀ := fun k => by
    have a : (c k : ℝ) ≤ n k := by exact_mod_cast (box_mem.mp hn k).1
    have fk := tones_ge f0 q0 k
    have f1 := f0.trans_le fk
    have b : (n k : ℝ) ≤ 1 / l ^ 2 * Real.log 32 / tones f₀ q k := by
      have m := (Geomcount.range_mem.mp many k).2
      rw [most, show (8 / (1 / 2) * (Fintype.card Bool : ℝ) : ℝ) = 32 by norm_num [Fintype.card_bool]] at m
      exact (Nat.cast_le.mpr m).trans (Nat.floor_le (by positivity))
    calc l ^ 2 * c k ≤ l ^ 2 * (1 / l ^ 2 * Real.log 32 / tones f₀ q k) := mul_le_mul_of_nonneg_left (a.trans b) l2.le
      _ = Real.log 32 / tones f₀ q k := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left L0 f0 fk
  have low : 1 / (64 * f₀) ≤ l ^ 2 * c false := by
    have a : (n false : ℝ) + 1 ≤ c false + 2 * J := by exact_mod_cast (box_mem.mp hn false).2
    have b : 1 / l ^ 2 / (32 * f₀) < n false + 1 := by
      have m := (Geomcount.range_mem.mp many false).1
      rw [least, show (8 / (1 / 2) * (Fintype.card Bool : ℝ) * tones f₀ q false : ℝ) = 32 * f₀ by norm_num [Fintype.card_bool, tones, Twohands.rate]] at m
      refine (Nat.lt_floor_add_one _).trans_le ?_
      exact_mod_cast Nat.add_le_add_right m 1
    have e : l ^ 2 * (1 / l ^ 2 / (32 * f₀)) = 1 / (64 * f₀) + 1 / (64 * f₀) := by field_simp; norm_num
    have k := mul_le_mul_of_nonneg_left (b.le.trans a) l2.le
    rw [e, mul_add] at k
    linarith
  have top : ∀ k, |ρ k| ≤ |ρ false| + |ρ true| := fun k => by
    cases k
    · linarith [abs_nonneg (ρ true)]
    · linarith [abs_nonneg (ρ false)]
  have up : ∀ k, 2 * |ρ k| * √(l ^ 2 * c k) ≤ 2 * (|ρ false| + |ρ true|) * √(Real.log 32 / f₀) := fun k =>
    mul_le_mul (mul_le_mul_of_nonneg_left (top k) two_pos.le) (Real.sqrt_le_sqrt (high k)) (Real.sqrt_nonneg _) (by positivity)
  intro a ha
  have j : (0 : ℝ) < J := by exact_mod_cast J0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show _ ≤ |2 * (l * ρ false * √(c false : ℝ))|
    rw [strength l0]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt low) (by positivity)
  · show |2 * (l * ρ false * √(c false : ℝ))| ≤ _
    rw [strength l0]
    exact up false
  · show |2 * (l * ρ true * √(c true : ℝ))| ≤ _
    rw [strength l0]
    exact up true
  · show 0 ≤ (a : ℝ) * (Real.pi / J)
    positivity
  · show (a : ℝ) * (Real.pi / J) ≤ 2 * Real.pi
    have a2 : (a : ℝ) ≤ 2 * J := by exact_mod_cast ha.le
    calc (a : ℝ) * (Real.pi / J) ≤ 2 * J * (Real.pi / J) := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ = 2 * Real.pi := by field_simp

omit [InnerProductSpace ℂ W] in
/-- **Good cells are often found.** At least half of the state lies in `K`, and at least three quarters lie in the cells. If every cell that meets `K` is in `C`, then at least one quarter lies in the cells of `C`. -/
theorem often_strong {J : ℕ} {S : Finset ℕ} (wide : Wide J S) {Φ : (Bool →₀ ℕ) → W} (one : HasSum (fun n => ‖Φ n‖ ^ 2) 1) (cover : 3 / 4 ≤ ∑ c ∈ cells Bool S, ∑ n ∈ box J c, ‖Φ n‖ ^ 2) {K : Finset (Bool →₀ ℕ)} (half : 1 / 2 ≤ ∑ n ∈ K, ‖Φ n‖ ^ 2)
    {C : Finset (Bool → ℕ)} (sub : C ⊆ cells Bool S) (meets : ∀ c ∈ cells Bool S, ∀ n ∈ box J c, n ∈ K → c ∈ C) : 1 / 4 ≤ ∑ c ∈ C, ∑ n ∈ box J c, ‖Φ n‖ ^ 2 := by
  classical
  have dis : ∀ c ∈ cells Bool S, ∀ c' ∈ cells Bool S, c ≠ c' → Disjoint (box J c) (box J c') := fun c hc c' hc' ne => cells_apart wide hc hc' ne
  rw [← Finset.sum_biUnion fun c hc c' hc' ne => dis c hc c' hc' ne] at cover
  rw [← Finset.sum_biUnion fun c hc c' hc' ne => dis c (sub hc) c' (sub hc') ne]
  have a := Finset.sum_union_inter (s₁ := (cells Bool S).biUnion (box J)) (s₂ := K) (f := fun n => ‖Φ n‖ ^ 2)
  have b : ∑ n ∈ (cells Bool S).biUnion (box J) ∪ K, ‖Φ n‖ ^ 2 ≤ 1 := sum_le_hasSum _ (fun _ _ => sq_nonneg _) one
  have c : ∑ n ∈ (cells Bool S).biUnion (box J) ∩ K, ‖Φ n‖ ^ 2 ≤ ∑ n ∈ C.biUnion (box J), ‖Φ n‖ ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun _ _ _ => sq_nonneg _
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hn
    obtain ⟨c, hc, hn⟩ := Finset.mem_biUnion.mp h1
    exact Finset.mem_biUnion.mpr ⟨c, meets c hc n hn h2, hn⟩
  linarith

/-- **With good cuts the rest is small**: it is at most the strength of the coupling times `l² J` and the load at the ends of the cells. -/
theorem small_rest [CompleteSpace W] {J : ℕ} (J0 : J ≠ 0) {S : Finset ℕ} (wide : Wide J S) {V : Set ℕ} (ends : Ends J S V) (d : W →L[ℂ] W) (ρ : Bool → ℝ) (l : ℝ) {Φ : (Bool →₀ ℕ) → W} (fin : Finite_mean Φ) {z : Bool → ℂ} (hz : ∀ k, ‖z k‖ = 1) :
    ∑ c ∈ cells Bool S, ∑ m ∈ box J c, ‖∑ k, (more J c (fun k => ((l * ρ k : ℝ) : ℂ) • d) Φ z k m + less J c (fun k => ((l * ρ k : ℝ) : ℂ) • d) Φ z k m)‖ ^ 2 ≤ 32 * (ρ true ^ 2 + ρ false ^ 2) * ‖d‖ ^ 2 * (l ^ 2 * J + load l Φ V) := by
  refine (strays J0 wide ends _ fin.one fin.adds hz).trans ?_
  have e : ∀ k, ‖((l * ρ k : ℝ) : ℂ) • d‖ ^ 2 * (J + ∑' n, heavy Φ k V n) ≤ ρ k ^ 2 * (‖d‖ ^ 2 * (l ^ 2 * J + load l Φ V)) := fun k => by
    have a := load_heavy l fin k V
    have b : ‖((l * ρ k : ℝ) : ℂ) • d‖ ^ 2 = l ^ 2 * (ρ k ^ 2 * ‖d‖ ^ 2) := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [b]
    have k := mul_le_mul_of_nonneg_left (add_le_add_left a (l ^ 2 * J)) (by positivity : 0 ≤ ρ k ^ 2 * ‖d‖ ^ 2)
    refine le_trans (le_of_eq ?_) (k.trans (le_of_eq ?_)) <;> ring
  have s := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => e k
  rw [Fintype.sum_bool (fun k => ρ k ^ 2 * _)] at s
  rw [Fintype.card_bool, Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left s (by norm_num : (0 : ℝ) ≤ 16 * 2)).trans (le_of_eq ?_)
  ring

#print axioms tones_ge
#print axioms strength
#print axioms strong_cell
#print axioms often_strong
#print axioms small_rest
end Strongcells
