import LapseOneCompression

/-! # Symmetry forces one finite derivative order for every compressed hit -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory
set_option maxRecDepth 3500
open Torus TorusSpace
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {s : Study R (Torus.State μ F)} {a d : Ω → ℝ} {l p : R} {c : ℝ}

open Quantum.JetWard.Regulated (Jets jet)
open Quantum.Motion (L L_mono L_sq L_one L_smul)
variable {A : Ω → R →ₗ[ℝ] ℝ}
def hitMap (h : Readout s A) (N : R) : R →ₗ[ℝ] Torus.State μ F where
  toFun := s.hit N
  map_add' p q := by
    have he : (⟨s.F (p+q) s.ψ.val,s.keeps _⟩:s.D) =
        (⟨s.F p s.ψ.val,s.keeps _⟩ : s.D) + ⟨s.F q s.ψ.val,s.keeps _⟩ :=
      Subtype.ext (h.add p q _)
    simp only [Study.hit,he,map_add]
  map_smul' c p := by
    have he : (⟨s.F (c • p) s.ψ.val,s.keeps _⟩:s.D) =
        c • (⟨s.F p s.ψ.val,s.keeps _⟩ : s.D) := Subtype.ext (h.scale c p _)
    simp only [Study.hit,he,RingHom.id_apply,← Complex.coe_smul c,map_smul]

theorem hits_lower (h : Readout s A) (hs : Sym s l)
    (hr : ∀ p, s.hit l p ∈ s.D.topologicalClosure) : Lower (hitMap h l) := by
  refine lower_test (D:=s.D) hr (fun y => ?_)
  refine ⟨‖s.ψ.val‖ * ‖s.H l y‖,by positivity,fun δ hδ p hp => ?_⟩
  rw [show hitMap h l p = s.hit l p from rfl,hs p y,← mul_assoc]
  exact (matrix_bound _ _).trans (mul_le_mul_of_nonneg_right
    (h.norm _ hδ.le (test_eval hp)) (norm_nonneg _))

/-- The order m is fixed before a window or a Fourier direction is
chosen. No continuity in the lapse or momentum evolution is used. -/
theorem order [CompleteSpace F] (h : Readout s A) (hs : Sym s l) :
    ∃ m, Bounded (hitMap h.compressed l) m := by
  apply Lower.bounded
  apply hits_lower h.compressed hs.compressed
  intro p
  exact s.D.topologicalClosure.starProjection_apply_mem (s.hit l p)
#print axioms hits_lower
#print axioms order

end ADM.LapseShell.One
