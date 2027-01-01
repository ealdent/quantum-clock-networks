import ClockFlow.CommonPrefix
import ClockFlow.Excursion

/-! Projecting a cut program onto the bare frame gives one continuous
function. Its left and right restrictions fix the value at the seam. -/
noncomputable section
namespace ClockFlow.Transport
open Module Set
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] {m j : ℝ}

def JoinAt (F : ℝ → Frames E G m) (j : ℝ) (U : G ≃ₗᵢ[ℝ] G) :=
  ∀ u, ∃ h : ℝ → G, Continuous h ∧
    (∀ x ∈ Ioo 0 j, h x = (F x).Z u) ∧ (∀ x ∈ Ioo j 1, h x = U u)

theorem JoinAt.seam {F : ℝ → Frames E G m} {U : G ≃ₗᵢ[ℝ] G} (k : JoinAt F j U)
    (c : ∀ u, Continuous (fun x => (F x).Z u)) (p : 0 < j) (q : j < 1) (u : G) :
    (F j).Z u = U u := by
  obtain ⟨h,d,l,r⟩ := k u
  have a : EqOn h (fun x => (F x).Z u) (closure (Ioo 0 j)) :=
    Set.EqOn.closure l d (c u)
  have b : EqOn h (fun _ => U u) (closure (Ioo j 1)) :=
    Set.EqOn.closure r d continuous_const
  rw [closure_Ioo p.ne] at a
  rw [closure_Ioo q.ne] at b
  exact (a ⟨p.le,le_rfl⟩).symm.trans (b ⟨le_rfl,q.le⟩)

structure Test (F : ℝ → Frames E G m) (S : Set ℝ) : Prop where
  cont : ∀ u, Continuous (fun x => (F x).Z u)
  first : ∀ u, (F 0).Z u = u
  last : ∀ u, ‖(F 1).Z u‖ = ‖u‖
  cuts : ∀ x ∈ S, x ∈ Ioo (0:ℝ) 1 ∧ ∃ U, JoinAt F x U

namespace Test
variable {F : ℝ → Frames E G m} {S : Set ℝ} (p : Test F S)
include p

theorem unit {x : ℝ} (h : x = 0 ∨ x = 1 ∨ x ∈ closure S) (u : G) :
    ‖(F x).Z u‖ = ‖u‖ := by
  rcases h with rfl|rfl|h
  · rw [p.first]
  · exact p.last u
  have a : EqOn (fun t => ‖(F t).Z u‖) (fun _ => ‖u‖) S := by
    intro t h
    obtain ⟨k,U,b⟩ := p.cuts t h
    exact (congrArg norm (b.seam p.cont k.1 k.2 u)).trans (U.norm_map u)
  exact a.closure (p.cont u).norm continuous_const h

theorem recover (hm : 0 ≤ m) (dense : Ioo (0:ℝ) 1 ⊆ closure S)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (u : G) :
    (F x).V u = (F x).L ((F x).Z u) ∧ (F x).I u = (F x).J ((F x).Z u) ∧
    (F x).D u = (F x).K ((F x).Z u) := by
  have h := p.unit (.inr (.inr (dense hx))) u
  refine ⟨(F x).visible.exact _ h,(F x).current.exact _ h,?_⟩
  have e := (F x).speed hm u
  rw [h,sub_self,mul_zero] at e
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _))))

theorem dynamics (hm : 0 ≤ m) (dense : Ioo (0:ℝ) 1 ⊆ closure S)
    (h : ∀ u x, x ∈ Ioo (0:ℝ) 1 → HasDerivAt (fun t => (F t).Z u) ((F x).D u) x)
    (u : G) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => (F t).Z u) ((F x).K ((F x).Z u)) x :=
  (h u x hx).congr_deriv (p.recover hm dense x hx u).2.2

end Test
end ClockFlow.Transport
