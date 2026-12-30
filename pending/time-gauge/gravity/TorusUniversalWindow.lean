import TorusUniversalHessian

/-! # Positive curvature at all spectator configurations on one fixed clock window -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Universal
open TorusSpace Wheeler Filter Set
open AntiWick.Infinite (AllMode law)
open scoped InnerProductSpace
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

def Curved (u : Atlas s c) (a : ℝ) := ∀ d ∈ domain s a, ∀ g, 0 < curvature u g d

theorem curved_exists (u : Atlas s c) :
    ∃ a > 0, Window u a ∧ Curved u a := by
  obtain ⟨a,ha,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (u.near.and (positive u))
  exact ⟨a,ha,⟨ha,fun _ hd => (h hd).1⟩,fun _ hd => (h hd).2⟩

def atP (d : State) (g : Fin 5) (t : ℝ) : State :=
  (d.1,d.2.1,(Function.update d.2.2.1 g t,d.2.2.2))

theorem atP_mem (hd : d ∈ domain s a) (g : Fin 5) {t : ℝ} (ht : |t| ≤ a) :
    atP d g t ∈ domain s a := by
  rw [domain_iff] at hd ⊢
  have ha := (abs_nonneg _).trans ht
  refine ⟨hd.1,hd.2.1,(pi_norm_le_iff_of_nonneg ha).mpr ?_,hd.2.2.2⟩
  intro i
  by_cases e : i = g
  · simpa [atP,e,Real.norm_eq_abs] using ht
  · simpa [atP,e] using ((norm_le_pi_norm d.2.2.1 i).trans hd.2.2.1)

theorem atP_eq (d : State) (g : Fin 5) (t : ℝ) :
    atP d g t = atP d g 0 + t • direction g := by
  simp only [atP,direction,shearUnit,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  funext i
  by_cases e : i = g
  · subst i; simp
  · simp [e]

#print axioms curved_exists
#print axioms atP_mem
#print axioms atP_eq

end ADM.Quantum.TorusAtlas.Clip.Universal
