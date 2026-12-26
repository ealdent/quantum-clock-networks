import Formal.ClockPassagePaths
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
Fit the no-copy and partial-copy tests with a single compressed process.
The bound needs only subnormalization on each basis input. Every point of
the resulting region is realized by one four-dimensional unitary.
-/
noncomputable section
namespace ClockNetwork.PassageFit
open Finset ClockNetwork.Passage
open Complex (normSq)
open scoped ComplexConjugate

/-- Kraus index, output label, input label. -/
abbrev Family (L : Type*) := L → Label → Label → ℂ

variable {L : Type*} [Fintype L]

def baseline (K : Family L) : ℝ := ∑ l, normSq ((∑ j, K l j j) / 4)

def dephased (K : Family L) : ℝ := (∑ l, ∑ j, normSq (K l j j)) / 16

def observed (p : ℝ) (K : Family L) : ℝ := (1-p)*baseline K + p*dephased K

/-- Read with setting c, pass report j through the unknown compressed
process, then undo the same read. The entangled input and the return test
each contribute a factor 1/2. -/
def amplitude (c : Bool) (K : Family L) (l : L) (j : Label) : ℂ :=
  ∑ k, ∑ i, conj (reader c k i) * K l k j * reader c j i / 4

omit [Fintype L] in
theorem amplitude_eq (c : Bool) (K : Family L) (l : L) (j : Label) :
    amplitude c K l j = K l j j / 4 := by
  have term (k i : Label) :
      conj (reader c k i) * K l k j * reader c j i / 4 =
      (reader c j i * conj (reader c k i)) * (K l k j / 4) := by ring
  simp only [amplitude, term, ← sum_mul, rows]
  simp [ite_mul]

/-- Total return probability, with Kraus and hidden registers ignored. -/
def returnWeight (c : Bool) (p : ℝ) (K : Family L) : ℝ :=
  ∑ l, ∑ k, normSq (branch p (amplitude c K l) k)

private theorem quarter (z : ℂ) : normSq (z/4) = normSq z / 16 := by
  norm_num [Complex.normSq_div]

theorem returnWeight_eq (c : Bool) (K : Family L) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    returnWeight c p K = observed p K := by
  have avg (l : L) : (∑ j, K l j j / 4) = (∑ j, K l j j) / 4 := by
    simp only [div_eq_mul_inv, ← sum_mul]
  simp only [returnWeight, hidden_copy hp hu, amplitude_eq, avg, sum_add_distrib,
    ← mul_sum, observed, baseline, dephased, quarter]
  simp only [div_eq_mul_inv, ← sum_mul]

def Valid (K : Family L) : Prop := ∀ j, (∑ l, ∑ k, normSq (K l k j)) ≤ 1

def TP (K : Family L) : Prop :=
  ∀ i j, (∑ l, ∑ k, conj (K l k i) * K l k j) = if i = j then 1 else 0

theorem tp_valid (K : Family L) (h : TP K) : Valid K := by
  intro i
  apply le_of_eq
  apply Complex.ofReal_injective
  have h' := h i i
  have aux (z : ℂ) : conj z * z = (normSq z : ℂ) := by rw [mul_comm, Complex.mul_conj]
  simpa only [aux, if_true, Complex.ofReal_one, Complex.ofReal_sum] using h'

theorem baseline_nonneg (K : Family L) : 0 ≤ baseline K :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem bounds (K : Family L) (hv : Valid K) :
    baseline K / 4 ≤ dephased K ∧ dephased K ≤ 1/4 := by
  constructor
  · have hh := sum_le_sum (s := (univ : Finset L)) fun l _ => four_paths (fun j => K l j j)
    rw [← mul_sum] at hh
    simp only [baseline, dephased, quarter]
    simp only [div_eq_mul_inv, ← sum_mul]
    simp only [← div_eq_mul_inv]
    linarith
  · have col (j : Label) : (∑ l, normSq (K l j j)) ≤ 1 :=
      le_trans (sum_le_sum fun l _ => single_le_sum (f := fun k => normSq (K l k j))
        (fun k _ => Complex.normSq_nonneg _) (mem_univ j)) (hv j)
    have hh := sum_le_sum (s := univ) fun j _ => col j
    rw [sum_comm] at hh
    norm_num [Label] at hh
    unfold dephased
    linarith

theorem observed_bounds (K : Family L) (hv : Valid K) (p : ℝ) (hp : 0 ≤ p) :
    survival p * baseline K ≤ observed p K ∧ observed p K ≤ (1-p)*baseline K + p/4 := by
  obtain ⟨lo, hi⟩ := bounds K hv
  unfold survival observed
  constructor
  · linarith [mul_le_mul_of_nonneg_left lo hp]
  · linarith [mul_le_mul_of_nonneg_left hi hp]

/-- A single Kraus operator. In binary label order this is
(x I + i y Z + i z X) ⊗ I, with real x, y, z. -/
def rotation (x y z : ℝ) : Family Unit := fun _ k j =>
  if k = j then ⟨x, if j = 0 ∨ j = 1 then y else -y⟩
  else if k = j+2 then ⟨0,z⟩ else 0

set_option maxHeartbeats 1000000 in
theorem rotation_tp (x y z : ℝ) (h : x*x + y*y + z*z = 1) :
    TP (rotation x y z) := by
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp +decide [rotation, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im] <;>
    linarith

theorem rotation_baseline (x y z : ℝ) : baseline (rotation x y z) = x*x := by
  simp +decide [baseline, rotation, Fin.sum_univ_four]
  norm_num [Complex.normSq_apply, Complex.div_re, Complex.div_im]
  ring

theorem rotation_dephased (x y z : ℝ) : dephased (rotation x y z) = (x*x + y*y)/4 := by
  simp +decide [dephased, rotation, Fin.sum_univ_four, Complex.normSq_apply]
  ring

theorem realize (g t : ℝ) (hg : 0 ≤ g) (lo : g/4 ≤ t) (hi : t ≤ 1/4) :
    ∃ K : Family Unit, TP K ∧ baseline K = g ∧ dephased K = t := by
  have hx := Real.mul_self_sqrt hg
  have hy := Real.mul_self_sqrt (show 0 ≤ 4*t-g by linarith)
  have hz := Real.mul_self_sqrt (show 0 ≤ 1-4*t by linarith)
  refine ⟨rotation (Real.sqrt g) (Real.sqrt (4*t-g)) (Real.sqrt (1-4*t)), ?_, ?_, ?_⟩
  · apply rotation_tp
    rw [hx, hy, hz]
    ring
  · rw [rotation_baseline, hx]
  · rw [rotation_dephased, hx, hy]
    ring

/-- Even the entire response curve of an arbitrary compressed process
can be reproduced by a single fixed unitary for this particular test. -/
theorem simulate (K : Family L) (hv : Valid K) :
    ∃ U : Family Unit, TP U ∧ baseline U = baseline K ∧ dephased U = dephased K ∧
      ∀ (c : Bool) (p : ℝ), 0 ≤ p → p ≤ 1 → returnWeight c p U = returnWeight c p K := by
  obtain ⟨lo, hi⟩ := bounds K hv
  obtain ⟨U,hu,hb,hd⟩ := realize _ _ (baseline_nonneg K) lo hi
  refine ⟨U,hu,hb,hd,?_⟩
  intro c p hp hu'
  rw [returnWeight_eq c _ hp hu', returnWeight_eq c _ hp hu', observed, observed, hb, hd]

/-- Exact identification region. Necessity applies to all valid compressions,
and even one unitary suffices for attainment. Physically 0 ≤ p ≤ 1. -/
theorem region (g a p : ℝ) (hp : 0 ≤ p) :
    (∃ K : Family Unit, TP K ∧ baseline K = g ∧ observed p K = a) ↔
    0 ≤ g ∧ g ≤ 1 ∧ survival p * g ≤ a ∧ a ≤ (1-p)*g + p/4 := by
  constructor
  · rintro ⟨K,hk,rfl,rfl⟩
    have hv := tp_valid K hk
    obtain ⟨lo, hi⟩ := bounds K hv
    exact ⟨baseline_nonneg K, by linarith, observed_bounds K hv p hp⟩
  · rintro ⟨hg,hg',lo,hi⟩
    unfold survival at lo
    have ht : ∃ t : ℝ, g/4 ≤ t ∧ t ≤ 1/4 ∧ (1-p)*g + p*t = a := by
      rcases hp.eq_or_lt with h | h
      · subst p
        refine ⟨g/4, le_rfl, by linarith, ?_⟩
        linarith
      · refine ⟨(a-(1-p)*g)/p, (le_div_iff₀ h).mpr ?_, (div_le_iff₀ h).mpr ?_, ?_⟩
        · linarith
        · linarith
        · rw [mul_div_cancel₀ _ h.ne']
          ring
    obtain ⟨t,ht₁,ht₂,ha⟩ := ht
    obtain ⟨K,hk,hb,hd⟩ := realize g t hg ht₁ ht₂
    exact ⟨K,hk,hb, by rw [observed, hb, hd, ha]⟩

/-- Operational form. A single fixed unitary fits both settings in both
arms. The test in the first arm has no hidden copy. -/
theorem paired_region (g a p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    (∃ K : Family Unit, TP K ∧ ∀ c : Bool,
      returnWeight c 0 K = g ∧ returnWeight c p K = a) ↔
    0 ≤ g ∧ g ≤ 1 ∧ survival p * g ≤ a ∧ a ≤ (1-p)*g + p/4 := by
  rw [← region g a p hp]
  have clear (c : Bool) (K : Family Unit) : returnWeight c 0 K = baseline K := by
    rw [returnWeight_eq c K le_rfl zero_le_one]
    simp [observed]
  constructor
  · rintro ⟨K,hk,h⟩
    exact ⟨K,hk, by simpa only [clear, returnWeight_eq _ _ hp hu] using h false⟩
  · rintro ⟨K,hk,hb,ha⟩
    exact ⟨K,hk, fun c => by rw [clear, returnWeight_eq _ _ hp hu, hb, ha]; exact ⟨rfl,rfl⟩⟩

end ClockNetwork.PassageFit
