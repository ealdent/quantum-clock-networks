import TorusQuadraticTransitions
import TorusGravitonEscape

/-! The event that every signed slot in a finite set of sites is vacant.
It is a local letter in the neutral algebra, with arbitrary spectators. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Singular
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc End neutral vacuum Space)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Pair (left right restricted restricted_apply E_coord seated seated_cover down down_norm
  unitEntry state unit gain v Matched)
open Pair.Escape (project project_apply project_inner project_idem project_le project_distance
  mass_sum high high_injective high_bound floor_pos wave_floor approximate)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000

variable {i j : Site} {N M n m : ℕ} {x : ↥neutral} {z : ℂ} {μ : AllOcc}
  {s c a h t δ ε b : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S A : Finset Site}


def quiet (S : Finset Site) : Set AllOcc :=
  {μ | ∀ i ∈ S, ∀ b : Bool, (.inr (i,b) : AllMode) ∉ μ}

def clear (S : Finset Site) : End := project (quiet S)

def empty (i : Site) : End := restricted i 0 0

theorem inside_zero (S : Finset Site) : Inside S 0 := by
  intro i hi
  simp at hi

theorem quiet_iff (S : Finset Site) (μ : AllOcc) :
    μ ∈ quiet S ↔ insideOcc S μ = 0 := by
  rw [insideOcc_agree (inside_zero S)]
  simp [quiet]

theorem clear_letter (S : Finset Site) :
    clear S = letter (inside_zero S) (inside_zero S) rfl rfl := by
  refine ContinuousLinearMap.ext fun x => Subtype.ext (lp.ext (funext fun μ => ?_))
  rw [clear,project_apply,letter_apply,Letters.full_coord (inside_zero S)]
  by_cases h : μ ∈ quiet S
  · have hh := (quiet_iff S μ).mp h
    have he := occ_decompose S μ
    rw [hh] at he
    rw [if_pos h,if_pos hh,he]
  rw [if_neg h,if_neg (mt (quiet_iff S μ).mpr h)]

theorem clear_supported (S : Finset Site) : Supported S (clear S) := by
  rw [clear_letter]
  exact letter_supported _ _ _ _

theorem clear_idem (S : Finset Site) : clear S * clear S = clear S := by
  rw [clear_letter]
  exact letter_idem _ _

theorem clear_sa (S : Finset Site) : IsSelfAdjoint (clear S) := by
  rw [clear_letter]
  exact letter_self _ _

theorem clear_norm (S : Finset Site) : ‖clear S‖ = 1 := by
  rw [clear_letter]
  exact letter_norm _ _ _ _

theorem clear_inner (S : Finset Site) (x : ↥neutral) :
    (⟪x,clear S x⟫_ℂ).re = ‖clear S x‖^2 := by
  have h := project_inner (quiet S) x (project (quiet S) x)
  rw [project_idem] at h
  rw [clear,← h]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) (project (quiet S) x)

theorem quiet_singleton (i : Site) (μ : AllOcc) :
    μ ∈ quiet {i} ↔ left i ∉ μ ∧ right i ∉ μ := by
  simp [quiet,Bool.forall_bool,left,right,and_comm]

theorem clear_singleton (i : Site) : clear {i} = empty i := by
  refine ContinuousLinearMap.ext fun x => Subtype.ext (lp.ext (funext fun μ => ?_))
  obtain ⟨a,b,r,hl,hr,rfl⟩ := seated_cover (left i) (right i) μ
  rw [clear,project_apply,empty,restricted_apply,E_coord hl hr]
  have he : seated (left i) (right i) a b r ∈ quiet {i} ↔ a = 0 ∧ b = 0 := by
    rw [quiet_singleton]
    simp [seated,Multiset.mem_replicate,hl,hr,Pair.distinct i,(Pair.distinct i).symm]
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl,rfl⟩ := h
    rw [if_pos (he.mpr ⟨rfl,rfl⟩),if_pos ⟨rfl,rfl⟩]
  rw [if_neg (mt he.mp h),if_neg h]

theorem empty_supported (i : Site) : Supported {i} (empty i) := by
  rw [← clear_singleton]; exact clear_supported _

theorem empty_entry (i : Site) (x : ↥neutral) :
    (unitEntry i x.val 0 0).re = ‖empty i x‖^2 := by
  change (⟪x,empty i x⟫_ℂ).re = _
  rw [← clear_singleton,clear_inner]

theorem clear_insert (i : Site) (S : Finset Site) :
    clear (insert i S) = empty i * clear S := by
  rw [← clear_singleton]
  refine ContinuousLinearMap.ext fun x => Subtype.ext (lp.ext (funext fun μ => ?_))
  rw [ContinuousLinearMap.mul_apply,clear,clear,clear,project_apply,project_apply,project_apply]
  have he : μ ∈ quiet (insert i S) ↔ μ ∈ quiet {i} ∧ μ ∈ quiet S := by simp [quiet]
  by_cases h : μ ∈ quiet {i} <;> simp [he,h]

#print axioms clear_letter
#print axioms empty_entry
#print axioms clear_insert
end ADM.Quantum.Osgood.Quadratic.Singular
