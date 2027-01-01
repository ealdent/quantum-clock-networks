import ClockFlow.MeterChoi

/-! Construct a definite-charge Kraus representation directly
from the recorded Choi matrices. No one-parameter group is used. -/
noncomputable section
namespace ClockFlow.Meter
open Matrix Finset Flux
open scoped ComplexConjugate ComplexOrder
variable {I O : Type*} [Fintype I]

abbrev Mode (e : I → ℝ) := ↥(univ.image (gap e))
def mode (e : I → ℝ) (x : I × I) : Mode e :=
  ⟨gap e x,mem_image_of_mem _ (mem_univ x)⟩

abbrev Leg (e : I → ℝ) (O : Type*) := O × (I × I) × Mode e

def read (e : I → ℝ) (k : Leg e O) := k.1
def energyCost (e : I → ℝ) (k : Leg e O) : ℝ := k.2.2.val

def slice (e : I → ℝ) (G : O → Double I) (k : Leg e O) : Obs I :=
  Matrix.of fun a b => if mode e (b,a) = k.2.2 then G k.1 k.2.1 (b,a) else 0

theorem mode_law (e : I → ℝ) (G : O → Double I) :
    Simple e (energyCost e) (slice e G) := by
  intro k a b h
  by_cases t : mode e (b,a)=k.2.2
  · rw [energyCost,← t]
    exact sub_add_cancel (e b) (e a)
  simp [slice,t] at h

variable [Fintype O] [DecidableEq O] {e : I → ℝ} {D : O → Double I}

theorem rebuild (h : Definite e D)
    {G : O → Double I} (f : ∀ s i j, D s i j = ∑ k, G s k i * conj (G s k j)) :
    table (slice e G) (read e) = D := by
  funext s
  ext x y : 1
  rw [displayed,Fintype.sum_prod_type]
  rw [sum_eq_single s]
  rotate_left
  · intro r _ n
    simp [read,n]
  · simp
  simp only [read,if_true]
  rw [Fintype.sum_prod_type]
  rcases x with ⟨b,a⟩
  rcases y with ⟨d,c⟩
  by_cases t : mode e (b,a) = mode e (d,c)
  · rw [f]
    apply sum_congr rfl
    intro k _
    rw [sum_eq_single (mode e (d,c))]
    · simp [am,slice,t]
    · intro l _ n
      simp [am,slice,t,Ne.symm n]
    simp
  have z : D s (b,a) (d,c) = 0 := by
    by_contra n
    exact t (Subtype.ext (h s _ _ n))
  rw [z]
  apply sum_eq_zero
  intro k _
  apply sum_eq_zero
  intro m _
  by_cases u : mode e (b,a) = m
  · subst m
    simp [am,slice,Ne.symm t]
  simp [am,slice,u]

structure Instrument [DecidableEq I] (e : I → ℝ) (D : O → Double I) : Prop where
  pos : ∀ s, (D s).PosSemidef
  normal : Normal D
  law : Definite e D

variable [DecidableEq I]

theorem split_result (h : Instrument e D) :
    ∃ K : Leg e O → Obs I, Simple e (energyCost e) K ∧ Complete K ∧
      table K (read e) = D := by
  choose G g using fun s => gram_factor (h.pos s)
  have u := rebuild h.law g
  refine ⟨slice e G,mode_law e G,?_,u⟩
  rw [complete_iff _ (read e),u]
  exact h.normal

theorem instrument_of_columns {L : Type*} [Fintype L] {K : L → Obs I} {c : L → ℝ}
    (tag : L → O) (h : Simple e c K) (q : Complete K) : Instrument e (table K tag) :=
  ⟨table_pos _ _,(complete_iff K tag).mp q,definite h tag⟩

end ClockFlow.Meter
