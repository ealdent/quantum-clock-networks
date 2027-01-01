import SplitMomentCellBase

/-! # Putting both cell terms into the normalized family -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick SplitADM Cost
open Wave.Cube (Frequency side)
open Grid (gram)
open Cloud (S t Word)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

attribute [local irreducible] kinetic potential

abbrev CellSite (j : ℕ) := Site (W.index j)
abbrev CellBlock (j : ℕ) := Chart (W.index j) Slot
abbrev CellPoly := Grid.Poly Frequency Slot

variable {ι : Type} {j : ℕ}

/-- Absolute coefficient mass after a nonnegative weight on each word. -/
def weighted (P : Block ι) (w : List ι → ℝ) := ∑ i ∈ P.terms, |P.c i| * w (P.w i)

theorem weighted_one (P : Block ι) : weighted P (fun _ => 1) = mass P := by
  simp [weighted,mass]

theorem weighted_plus (P Q : Block ι) (w : List ι → ℝ) :
    weighted (P.plus Q) w = weighted P w + weighted Q w := by
  simp [weighted,Block.plus,Finset.sum_disjSum]

def damp (j : ℕ) (l : Word j Slot) : ℝ := (t j)⁻¹ ^ l.length

theorem damp_nonneg (j : ℕ) (l : Word j Slot) : 0 ≤ damp j l :=
  pow_nonneg (inv_nonneg.mpr (Cloud.t_pos j).le) _

/-- Put the fixed degree-ten normalization outside, restoring one power of t
for each letter when writing the same block with the normalized family. -/
def reweight (j : ℕ) (P : CellBlock j) : CellBlock j :=
  { P with c := fun i => P.c i * ((t j)⁻¹ ^ 10 * t j ^ (P.w i).length) }

def motion (j : ℕ) (x : CellSite j) := expand (W.index j) kinetic x
def curvature (j : ℕ) (x : CellSite j) := reweight j (expand (W.index j) potential x)
def whole (j : ℕ) (x : CellSite j) := (motion j x).plus (curvature j x)

private theorem rescale_wick (P : CellBlock j) :
    (reweight j P).wick (S j Slot) =
      ((t j:ℂ)⁻¹ ^ 10) • P.wick (W.system (W.index j) Slot) := by
  simp only [Block.wick,reweight,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Cloud.S_W,smul_smul,smul_smul]
  congr 1
  push_cast
  have ht : (t j:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Cloud.t_pos j).ne'
  rw [mul_assoc,mul_assoc,←mul_pow,mul_inv_cancel₀ ht,one_pow,mul_one,mul_comm]

private theorem rescale_exact (P : CellBlock j) (h : P.On (fun l => l.length = 10)) :
    P.wick (S j Slot) = ((t j:ℂ)⁻¹ ^ 10) • P.wick (W.system (W.index j) Slot) := by
  simp only [Block.wick,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases he : P.c i = 0
  · simp [he]
  rw [Cloud.S_W,h i hi he,smul_comm]

theorem cell_wick (j : ℕ) (x : CellSite j) : cell j x = (whole j x).wick (S j Slot) := by
  have hp : (motion j x).On (fun l => l.length = 10) :=
    (Peak.kinetic_support _ x).mono fun _ h => h.1
  rw [whole,Block.wick_plus,rescale_exact _ hp,curvature,rescale_wick,cell,expand,Block.wick_plus,
    smul_add]
  rfl

/-- Admissible labels for any nonzero summand of a cell centered at x. -/
def Admissible {n : ℕ} (x : Site n) (l : List (Addr n Slot)) : Prop :=
  l.length ≤ 10 ∧ localWords x l

theorem motion_support (j : ℕ) (x : CellSite j) : (motion j x).On (Admissible x) :=
  fun i hi hc => ⟨kinetic_degree x i hi,kinetic_local x i hi hc⟩

theorem curvature_support (j : ℕ) (x : CellSite j) : (curvature j x).On (Admissible x) := by
  intro i hi hc
  have he : (expand (W.index j) potential x).c i ≠ 0 := left_ne_zero_of_mul hc
  exact ⟨(potential_degree x i hi).trans (by decide),potential_local x i hi he⟩

theorem whole_support (j : ℕ) (x : CellSite j) : (whole j x).On (Admissible x) :=
  (motion_support j x).plus (curvature_support j x)

theorem apart_words {n : ℕ} {x y : Site n} {l m : List (Addr n Slot)}
    (hl : Admissible x l) (hm : Admissible y m) (he : y ∉ overlaps x) :
    ∀ a ∈ l, ∀ b ∈ m, a.1 ≠ b.1 :=
  fun _ ha _ hb e => he (common_letter hl.2 hm.2 ha hb e)

#print axioms weighted_one
#print axioms weighted_plus
#print axioms damp_nonneg
#print axioms cell_wick
#print axioms motion_support
#print axioms curvature_support
#print axioms whole_support
#print axioms apart_words
end ADM.Split.Moment
