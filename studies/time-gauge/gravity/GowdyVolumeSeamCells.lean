import GowdyVolumeSeamLinks

/-! # Arbitrary endpoints of a link

The two ordered fourth-degree monomials are self-adjoint even when
the factors at one site fail to commute. For the norm estimates the
two endpoints can be read from a two-site copy of the local polynomial.
-/
noncomputable section
namespace ADM.Gowdy.VolumeSeam
open VolumeGraph (P C model)
open VolumeRotor (Space SiteOp lattice)
open VolumeProp
open VolumeInfluence (comm Rate pull)
open VolumeSites (Control)
open scoped InnerProductSpace
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400
set_option maxRecDepth 3200

section
variable {R : Type} [NormedRing R] [NormedSpace ℝ R]
  [SMulCommClass ℝ R R] [IsScalarTower ℝ R R] {N : ℕ}

theorem cell_control {G : ZMod N × Fin 7 → R} {K t h d : ℝ} {Y : R}
    (ht : t ≤ h) (hf : ∀ i, Control Y d (G i) K) (i j : ZMod N) :
    Control Y d (cell G t i j) (VolumeSites.cellBound K h) := by
  let F : ZMod 2 × Fin 7 → R := fun a => G (if a.1 = 0 then i else j,a.2)
  have hc := VolumeSites.scaledControl F K ht 0 Y d (fun _ _ _ _ => hf _)
  simpa only [VolumeSites.scaledCell,F,zero_add,if_true,one_ne_zero,if_false,cell] using hc
end

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {x y : E →L[ℂ] E} {N : ℕ}

theorem square_sa (hx : IsSelfAdjoint x) : IsSelfAdjoint (x*x) := by
  rw [IsSelfAdjoint,star_mul,hx.star_eq]

theorem pair_sa (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    IsSelfAdjoint ((x*y)*(y*x)) := by
  rw [IsSelfAdjoint,star_mul,star_mul,star_mul,hx.star_eq,hy.star_eq]

theorem scale_sa (hx : IsSelfAdjoint x) (a : ℝ) : IsSelfAdjoint (a • x) :=
  IsSelfAdjoint.smul (show IsSelfAdjoint a from rfl) hx

theorem sum_sa [NeZero N] {f : ZMod N → E →L[ℂ] E} (hf : ∀ i, IsSelfAdjoint (f i)) :
    IsSelfAdjoint (∑ i, f i) := by
  rw [IsSelfAdjoint,star_sum]
  exact Finset.sum_congr rfl fun i _ => (hf i).star_eq

theorem cell_sa {G : ZMod N × Fin 7 → E →L[ℂ] E} (hg : ∀ i, IsSelfAdjoint (G i))
    (t : ℝ) (i j : ZMod N) : IsSelfAdjoint (cell G t i j) := by
  have hq := (hg (j,1)).sub (hg (i,1))
  have hψ := (hg (j,3)).sub (hg (i,3))
  exact ((square_sa (hg (i,2))).add (pair_sa hψ (hg (i,5)))).add
    (scale_sa ((square_sa hq).add (pair_sa (hg (i,4)) (hg (i,6)))) _)
end

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ}
local notation "A" => lattice N m δ η hbar
local notation "F" => generators N m δ η hbar

theorem generators_sa (i : ZMod N × Fin 7) : IsSelfAdjoint (F i) := by
  rcases i with ⟨i,r⟩
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change IsSelfAdjoint (0 : SiteOp N m)
    erw [IsSelfAdjoint,star_zero]
  · exact VolumeRotor.q_sa δ η hbar i
  · exact scale_sa (VolumeRotor.p_sa δ η hbar i) (VolumeGraph.spacing N)
  · exact VolumeRotor.ψ_sa δ η hbar i
  · exact scale_sa (VolumeRotor.M_sa δ η hbar i) (VolumeGraph.spacing N)
  · exact VolumeRotor.up_sa δ η hbar i
  · exact VolumeRotor.down_sa δ η hbar i

theorem total_sa (next : ZMod N → ZMod N) (t : ℝ) :
    IsSelfAdjoint (total F next t) :=
  sum_sa (fun i => cell_sa (G := F) generators_sa t i (next i))


#print axioms cell_control
#print axioms square_sa
#print axioms pair_sa
#print axioms scale_sa
#print axioms sum_sa
#print axioms cell_sa
#print axioms generators_sa
#print axioms total_sa
end ADM.Gowdy.VolumeSeam
