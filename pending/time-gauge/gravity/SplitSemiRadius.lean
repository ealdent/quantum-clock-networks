import SplitSemiLevel
import SplitSemiUniform
import SplitFinite

/-! # One nonzero fluctuation threshold per grid, chosen before all smooth data -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM (Slot)
open Repeat (End Fock)
open Moment (CellPoly)
open FiniteCut MvPolynomial
open SplitWick.Wave.Cube (Frequency)
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A
abbrev Occ := Energy.Occ Frequency Slot
abbrev History := List (SplitLimit.Tree Slot)

def tolerance (j : ℕ) := (((j:ℝ)+1)^(j+1))⁻¹

theorem tol_pos (j : ℕ) : 0 < tolerance j := by unfold tolerance; positivity

def basic (m : Occ) : CellPoly := monomial m 1

/-- A single accuracy test for each spatial grid, before lapse or geometry data are chosen. -/
def Pass (j : ℕ) (d : ℝ) : Prop :=
  ∀ m ∈ seed j, ∀ t : Test (W.index j), t.level ≤ j →
    ∀ x : Config (W.index j) Slot, (∀ a, |x a| ≤ (j:ℝ)+1) →
      t.error d x (basic m) < tolerance j

theorem eventually_pass (j : ℕ) : ∀ᶠ d in 𝓝[>] (0:ℝ), Pass j d := by
  unfold Pass
  apply (Finset.eventually_all _).mpr
  intro m _
  apply (Set.Finite.eventually_all (Test.level_finite (W.index j) j)).mpr
  intro t _
  exact t.uniform (basic m) _ (tol_pos j)

/-- The threshold does not depend on any fixed word, state, or classical configuration. -/
theorem choose_radius (j : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ tolerance j ∧ ∀ d : ℝ, 0 < d → d ≤ δ → Pass j d := by
  obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (eventually_pass j)
  change 0 < r at hr
  refine ⟨min (r/2) (tolerance j),lt_min (by linarith) (tol_pos j),min_le_right _ _,?_⟩
  exact fun d hd hk => h ⟨hd,lt_of_le_of_lt (hk.trans (min_le_left _ _)) (by linarith)⟩

def radius (j : ℕ) : ℝ := Classical.choose (choose_radius j)
theorem radius_pos (j : ℕ) : 0 < radius j := (Classical.choose_spec (choose_radius j)).1

def Small (d : ℕ → ℝ) : Prop := ∀ᶠ j in atTop, 0 < d j ∧ d j ≤ radius j

theorem radius_small : Small radius := Eventually.of_forall fun j => ⟨radius_pos j,le_rfl⟩

theorem Small.pass {d : ℕ → ℝ} (h : Small d) : ∀ᶠ j in atTop, Pass j (d j) :=
  h.mono fun j hj => (Classical.choose_spec (choose_radius j)).2.2 _ hj.1 hj.2

#print axioms tol_pos
#print axioms eventually_pass
#print axioms choose_radius
#print axioms radius_pos
#print axioms radius_small
#print axioms Small.pass

end ADM.Split.Semi
