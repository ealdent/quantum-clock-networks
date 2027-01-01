import TorusQuadraticSingularDisjoint
import TorusQuadraticSingularMixed
import TorusQuadraticConsistency

/-! The local witnesses commute eventually with each fixed supported
operation. Disjointness does not require any assumption on a generated
observable algebra or the existence of a global Hilbert implementer. -/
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


variable {P Q : End}

theorem restricted_commutes (hp : Supported A P) (hi : i ∉ A) (n m : ℕ) :
    Commute P (restricted i n m) := by
  obtain ⟨F,hF,h⟩ := hp
  have ho (b : Bool) : ∀ j ∈ A, ∀ d : Bool, (.inr (i,b) : AllMode) ≠ .inr (j,d) := by
    intro j hj d he
    have hij : i = j := congrArg Prod.fst (Sum.inr.inj he)
    exact hi (hij.symm ▸ hj)
  have hg : Commute F (Pair.E i n m) :=
    (h _ (ho true) n m).mul_right (h _ (ho false) n m)
  refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hF,
    restricted_apply,restricted_apply,hF,← ContinuousLinearMap.mul_apply,hg.eq]
  rfl

theorem down_commutes (hp : Supported A P) (hi : i ∉ A) (n : ℕ) :
    Commute P (down i n) := by
  induction n with
  | zero => simp [down]
  | succ n ih =>
    rw [down,Finset.sum_range_succ]
    exact ih.add_right (restricted_commutes hp hi n (n+1))

theorem clear_commutes (hp : Supported A P) (h : Disjoint A S) :
    Commute P (clear S) := by
  induction S using Finset.induction_on with
  | empty =>
    have hz : clear ∅ = 1 := by
      refine ContinuousLinearMap.ext fun x => Subtype.ext (lp.ext (funext fun μ => ?_))
      rw [clear,project_apply,if_pos (by simp [quiet])]
      rfl
    rw [hz]
    exact Commute.one_right _
  | @insert i S hi ih =>
    have h₁ : i ∉ A := fun h' => Finset.disjoint_left.mp h h' (Finset.mem_insert_self _ _)
    rw [clear_insert]
    exact (restricted_commutes hp h₁ 0 0).mul_right
      (ih (Disjoint.mono_right (Finset.subset_insert _ _) h))

theorem probe_central (hp : Supported A P) :
    ∀ᶠ n : ℕ in atTop, Commute P (probe n) := by
  filter_upwards [high_vacates.avoids A] with n hn
  exact down_commutes hp (fun h => Finset.disjoint_left.mp hn h (Finset.mem_singleton_self _)) n

theorem clear_central (hp : Supported A P) :
    ∀ᶠ n : ℕ in atTop, Commute P (clear (band n)) :=
  (band_vacates.avoids A).mono fun _ h => clear_commutes hp h

theorem transport_commutes (w : Window u a) (ht : |t| ≤ a)
    (hp : Supported A P) (hq : Supported S Q) (hc : Commute P Q) :
    Commute (transport s c A 0 t P) (transport s c S 0 t Q) := by
  have hz : |(0:ℝ)| ≤ a := by simpa using w.pos.le
  unfold Commute SemiconjBy
  rw [agree_subset (B:=A ∪ S) w hp Finset.subset_union_left hz ht,
    agree_subset (B:=A ∪ S) w hq Finset.subset_union_right hz ht,
    ← transport_mul,← transport_mul,hc.eq]

theorem probe_transport_central (w : Window u a) (ht : |t| ≤ a) (hp : Supported A P) :
    ∀ᶠ n : ℕ in atTop, Commute (transport s c A 0 t P)
      (transport s c {high n} 0 t (probe n)) :=
  (probe_central hp).mono fun n h => transport_commutes w ht hp (probe_local n).1 h

theorem clear_transport_central (w : Window u a) (ht : |t| ≤ a) (hp : Supported A P) :
    ∀ᶠ n : ℕ in atTop, Commute (transport s c A 0 t P)
      (transport s c (band n) 0 t (clear (band n))) :=
  (clear_central hp).mono fun _ h => transport_commutes w ht hp (clear_supported _) h

#print axioms probe_central
#print axioms clear_central
#print axioms probe_transport_central
#print axioms clear_transport_central
#print axioms evolved_probe
#print axioms disjoint
#print axioms maximal_gap
end ADM.Quantum.Osgood.Quadratic.Singular
