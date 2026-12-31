import TorusShearUniformProtocol

/-! # Finite calibration data, with a tag for a query of unknown duration -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate.Counter
open Set Trials
open scoped Classical

/-- Reference durations are spaced τ/12 apart and lie in [-T,T]. -/
abbrev Grid (T τ : ℝ) := Fin (⌈(T+T)/(τ/12)⌉₊ + 1)

def reference (T τ : ℝ) (i : Grid T τ) : ℝ := min T ((i.val:ℝ)*(τ/12) - T)

abbrev Tag (T τ : ℝ) := Option (Grid T τ)

abbrev Sample (T τ : ℝ) := Tag T τ × Bool

/-- The tag none denotes the query to be timed. -/
def duration (T τ t : ℝ) : Tag T τ → ℝ
  | none => t
  | some i => reference T τ i

variable {T τ t : ℝ}

theorem reference_bound (hT : 0 < T) (hτ : 0 < τ) (i : Grid T τ) :
    |reference T τ i| ≤ T := by
  unfold reference
  rw [abs_le]
  exact ⟨le_min (by linarith only [hT])
    (by linarith only [show 0 ≤ (i.val:ℝ)*(τ/12) by positivity]),min_le_left _ _⟩

theorem reference_near (hτ : 0 < τ) (ht : |t| ≤ T) :
    ∃ i : Grid T τ, |reference T τ i - t| < τ/12 := by
  have ht' := abs_le.mp ht
  have hu : 0 < τ/12 := by positivity
  let s := (t+T)/(τ/12)
  have hs : 0 ≤ s := div_nonneg (by linarith only [ht'.1]) hu.le
  have hfloor := Nat.floor_le hs
  have hi := hfloor.trans ((div_le_div_of_nonneg_right
    (add_le_add_right ht'.2 T) hu.le).trans (Nat.le_ceil ((T+T)/(τ/12))))
  let i : Grid T τ := ⟨⌊s⌋₊,Nat.lt_succ_of_le (Nat.cast_le.mp hi)⟩
  refine ⟨i,?_⟩
  have hlo := (le_div_iff₀ hu).mp hfloor
  have hhi := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one s)
  have hle : (⌊s⌋₊:ℝ)*(τ/12)-T ≤ T := by linarith only [hlo,ht'.2]
  change |min T ((⌊s⌋₊:ℝ)*(τ/12)-T)-t| < τ/12
  rw [min_eq_right hle,abs_lt]
  constructor <;> linarith only [hhi,hlo,hu]

/-- A uniform draw of either a calibration tag or the unknown-duration
tag, followed by one binary measurement. -/
def tagged (T τ t : ℝ) (P : ℝ → ℝ) (i : Sample T τ) :=
  binary (P (duration T τ t i.1)) i.2 / (Fintype.card (Tag T τ) : ℝ)

theorem tagged_total (T τ t : ℝ) (P : ℝ → ℝ) : ∑ i, tagged T τ t P i = 1 := by
  have hm : 0 < (Fintype.card (Tag T τ):ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_prod_type]
  simp only [tagged,← Finset.sum_div,binary_total,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one]
  exact div_self hm.ne'

theorem tagged_pos {P : ℝ → ℝ} (hT : 0 < T) (hτ : 0 < τ) (ht : |t| ≤ T)
    (hP : ∀ y, |y| ≤ T → P y ∈ Icc (0:ℝ) 1) (i : Sample T τ) :
    0 ≤ tagged T τ t P i := by
  have hi : |duration T τ t i.1| ≤ T := by
    cases i.1 with
    | none => exact ht
    | some k => exact reference_bound hT hτ k
  exact div_nonneg (binary_pos (hP _ hi) _) (Nat.cast_nonneg _)

/-- The decoder compares joint counts. Each tag has the same prior weight,
so no random denominator or rejection of empty tags is needed. -/
def closest (T τ : ℝ) (f : Tag T τ → ℝ) : Grid T τ :=
  (Finset.exists_min_image Finset.univ (fun i : Grid T τ => |f (some i) - f none|)
    Finset.univ_nonempty).choose

theorem closest_bound (T τ : ℝ) (f : Tag T τ → ℝ) (i : Grid T τ) :
    |f (some (closest T τ f)) - f none| ≤ |f (some i) - f none| :=
  (Finset.exists_min_image Finset.univ (fun i : Grid T τ => |f (some i) - f none|)
    Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ _)

def estimate (T τ : ℝ) {N : ℕ} (a : Record (Sample T τ) N) : ℝ :=
  reference T τ (closest T τ fun k => Fintype.card (Tag T τ) * empirical a (k,true))

#print axioms Grid
#print axioms reference
#print axioms Tag
#print axioms Sample
#print axioms duration
#print axioms reference_bound
#print axioms reference_near
#print axioms tagged
#print axioms tagged_total
#print axioms tagged_pos
#print axioms closest
#print axioms closest_bound
#print axioms estimate
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate.Counter
