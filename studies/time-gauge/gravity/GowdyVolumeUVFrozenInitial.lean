import GowdyHistoryAutonomous
import GowdyHistoryTestUnique

/-! # A dense set of global autonomous solutions suffices -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Frozen
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History (Dynamics)
open scoped InnerProductSpace ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {G : Submodule ℂ (E × E)}

def initial (G : Submodule ℂ (E × E)) : Submodule ℂ E :=
  (Dynamics.strongPaths (fun _ => G)).map (LinearMap.proj (0:ℝ))

theorem initial_iff {x : E} :
    x ∈ initial G ↔ ∃ u : ℝ → E, u ∈ Dynamics.strongPaths (fun _ => G) ∧ u 0 = x :=
  Iff.rfl

theorem fixed_hasDeriv (H : LinearPMap ℂ E E) (hg : H.graph = G) {u : ℝ → E}
    (hu : u ∈ Dynamics.strongPaths (fun _ => G)) (t : ℝ) :
    ∃ h : u t ∈ H.domain, HasDerivAt u ((-Complex.I) • H ⟨u t,h⟩) t := by
  have he := hu.2 t
  change (u t,Complex.I • deriv u t) ∈ G at he
  rw [← hg] at he
  obtain ⟨z,hz,h⟩ := H.mem_graph_iff.mp he
  change z.val = u t at hz
  have hm := hz ▸ z.property
  refine ⟨hm,?_⟩
  rw [show (⟨u t,hm⟩ : H.domain) = z from Subtype.ext hz.symm,h]
  dsimp only
  rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  exact (hu.1 t).hasDerivAt

theorem fixed_norm_const (hs : ∀ x y z w, (x,y) ∈ G → (z,w) ∈ G → ⟪y,z⟫_ℂ = ⟪x,w⟫_ℂ)
    {u : ℝ → E} (hu : u ∈ Dynamics.strongPaths (fun _ => G)) (t : ℝ) :
    ‖u t‖ = ‖u 0‖ := by
  have he := (Dynamics.strong_byParts (G := fun _ => G) (fun _ => hs) hu).constant hu 0 t
  have h : ‖u t‖^2 = ‖u 0‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),he]
  nlinarith [norm_nonneg (u t),norm_nonneg (u 0)]

variable [CompleteSpace E]

theorem fixed_selfAdjoint (H : LinearPMap ℂ E E) (hg : H.graph = G) (hc : H.IsClosed)
    (hs : H.IsFormalAdjoint H)
    (hs' : ∀ x y z w, (x,y) ∈ G → (z,w) ∈ G → ⟪y,z⟫_ℂ = ⟪x,w⟫_ℂ)
    (hd : Dense (initial G : Set E)) : IsSelfAdjoint H := by
  refine History.autonomous_selfAdjoint H hc hs (hd.mono ?_)
  intro x hx
  obtain ⟨u,hu,rfl⟩ := initial_iff.mp hx
  exact ⟨u,rfl,fixed_norm_const hs' hu,fixed_hasDeriv H hg hu⟩

#print axioms initial_iff
#print axioms fixed_hasDeriv
#print axioms fixed_norm_const
#print axioms fixed_selfAdjoint

end ADM.Gowdy.VolumeUV.Frozen
