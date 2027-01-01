import TorusGravitonBase

/-! # A deterministic collection of positive lattice modes off the axes

A paired site already includes both traveling directions. Use polarization
zero once per forward ray. On every row there are n² nearby x entries and
two transverse coordinates each take n⁵ possible values.
-/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open LatticeCharge (Site idx)
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace Wedge

def rows (n : ℕ) := Finset.range (n^5) ×ˢ Finset.range (n^5)

def point (n : ℕ) (u : ℕ × ℕ) (j : ℕ) : Site :=
  (⟨![((n^4 + 1 + j : ℕ) : ℤ),((n^5 + u.1 : ℕ) : ℤ),((n^5 + u.2 : ℕ) : ℤ)],by
    left
    change (0 : ℤ) < ((n^4 + 1 + j : ℕ) : ℤ)
    positivity⟩,0)

theorem injective (n : ℕ) :
    Function.Injective (fun p : (ℕ × ℕ) × ℕ => point n p.1 p.2) := by
  rintro ⟨⟨y,z⟩,j⟩ ⟨⟨v,w⟩,k⟩ h
  have hx := congrArg (fun i : Site => i.1.val 0) h
  have hy := congrArg (fun i : Site => i.1.val 1) h
  have hz := congrArg (fun i : Site => i.1.val 2) h
  simp [point] at hx hy hz
  exact Prod.ext (Prod.ext hy hz) hx

theorem card_rows (n : ℕ) : (rows n).card = n^10 := by
  rw [rows,Finset.card_product,Finset.card_range,←pow_add]

theorem freq_eq (n : ℕ) (u : ℕ × ℕ) (j : ℕ) :
    siteFreq (point n u j) = Real.sqrt
      (((n:ℝ)^4 + 1 + j)^2 + ((n:ℝ)^5 + u.1)^2 + ((n:ℝ)^5 + u.2)^2) := by
  change Real.sqrt (∑ k : Fin 3, ((point n u j).1.val k : ℝ)^2) = _
  rw [Fin.sum_univ_three]
  simp [point]

theorem row_valid {n : ℕ} {u : ℕ × ℕ} (hu : u ∈ rows n) :
    u.1 < n^5 ∧ u.2 < n^5 := by simpa [rows] using hu

theorem pos_of_row {n : ℕ} {u : ℕ × ℕ} (hu : u ∈ rows n) : 0 < n := by
  have h := (row_valid hu).1
  exact Nat.pos_of_ne_zero (fun e => by simp [e] at h)

theorem freq_bounds {n : ℕ} {u : ℕ × ℕ} {j : ℕ} (hu : u ∈ rows n) (hj : j < n^2) :
    (n:ℝ)^5 ≤ siteFreq (point n u j) ∧ siteFreq (point n u j) ≤ 4*(n:ℝ)^5 := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast pos_of_row hu
  have hy : (u.1:ℝ) ≤ (n:ℝ)^5 := by exact_mod_cast (row_valid hu).1.le
  have hz : (u.2:ℝ) ≤ (n:ℝ)^5 := by exact_mod_cast (row_valid hu).2.le
  have hx : (j:ℝ)+1 ≤ (n:ℝ)^2 := by exact_mod_cast hj
  have h₁ : (n:ℝ)^4 + 1 + j ≤ 2*(n:ℝ)^5 := by
    linarith only [hx,pow_le_pow_right₀ hn (show 4 ≤ 5 by decide),
      pow_le_pow_right₀ hn (show 2 ≤ 5 by decide)]
  rw [freq_eq]
  constructor
  · rw [Real.le_sqrt (by positivity) (by positivity)]
    exact ((pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (Nat.cast_nonneg u.1)) 2).trans
      (le_add_of_nonneg_left (sq_nonneg _))).trans (le_add_of_nonneg_right (sq_nonneg _))
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have h₂ : (n:ℝ)^5 + u.1 ≤ 2*(n:ℝ)^5 := by linarith only [hy]
  have h₃ : (n:ℝ)^5 + u.2 ≤ 2*(n:ℝ)^5 := by linarith only [hz]
  nlinarith only [pow_le_pow_left₀ (by positivity) h₁ 2,pow_le_pow_left₀ (by positivity) h₂ 2,
    pow_le_pow_left₀ (by positivity) h₃ 2,sq_nonneg ((n:ℝ)^5)]

end Wedge

def wedge (n : ℕ) : Finset Site :=
  (Wedge.rows n ×ˢ Finset.range (n^2)).image (fun p => Wedge.point n p.1 p.2)

theorem wedge_card (n : ℕ) : (wedge n).card = n^12 := by
  rw [wedge,Finset.card_image_of_injective _ (Wedge.injective n),
    Finset.card_product,Wedge.card_rows,Finset.card_range,←pow_add]

theorem wedge_nonempty {n : ℕ} (hn : 0 < n) : (wedge n).Nonempty :=
  Finset.card_pos.mp (by rw [wedge_card]; positivity)

theorem wedge_mem {n : ℕ} {i : Site} (hi : i ∈ wedge n) :
    ∃ u ∈ Wedge.rows n, ∃ j < n^2, i = Wedge.point n u j := by
  obtain ⟨⟨u,j⟩,h,rfl⟩ := Finset.mem_image.mp hi
  exact ⟨u,(Finset.mem_product.mp h).1,j,Finset.mem_range.mp (Finset.mem_product.mp h).2,rfl⟩

theorem wedge_freq {n : ℕ} {i : Site} (hi : i ∈ wedge n) :
    (n:ℝ)^5 ≤ siteFreq i ∧ siteFreq i ≤ 4*(n:ℝ)^5 := by
  obtain ⟨_,hu,_,hj,rfl⟩ := wedge_mem hi
  exact Wedge.freq_bounds hu hj

theorem wedge_off_axis {n : ℕ} {i : Site} (hi : i ∈ wedge n) : 0 < i.1.val 1 := by
  obtain ⟨u,hu,j,_,rfl⟩ := wedge_mem hi
  have hn := Wedge.pos_of_row hu
  change (0:ℤ) < ((n^5+u.1 : ℕ) : ℤ)
  positivity

theorem wedge_pol {n : ℕ} {i : Site} (hi : i ∈ wedge n) : i.2 = 0 := by
  obtain ⟨_,_,_,_,rfl⟩ := wedge_mem hi
  rfl

theorem wedge_disjoint {n : ℕ} {S : Finset Site} (h : ∀ i ∈ S, i.1.val 1 = 0) :
    Disjoint (wedge n) S := by
  exact Finset.disjoint_left.mpr (fun i hi hs => (wedge_off_axis hi).ne' (h i hs))

theorem wedge_sum (n : ℕ) (f : Site → ℝ) :
    ∑ i ∈ wedge n, f i =
      ∑ u ∈ Wedge.rows n, ∑ j ∈ Finset.range (n^2), f (Wedge.point n u j) := by
  rw [wedge,Finset.sum_image (Wedge.injective n).injOn,Finset.sum_product]

#print axioms Wedge.freq_eq
#print axioms wedge_card
#print axioms wedge_freq
#print axioms wedge_disjoint
#print axioms wedge_sum

end ADM.Quantum.Osgood.Pair
