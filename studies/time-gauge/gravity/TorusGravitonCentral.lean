import TorusGravitonCentralFull
import TorusGravitonCentralTransfer

/-! # The locality boundary for the two gravitational meters

The same branches can lose all interference against fixed quasi-local
tests and retain a nonzero interference signal against one fixed bounded
projection on a subsequence. The latter requires escape of both branches.
-/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Central
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral Space AllMode AllOcc)
open Sample (Hilbert)
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {S T : Finset Site} {A B : End} {i : Site} {m n : ℕ}


variable {x y : ℝ → Hilbert}

/-- The projection is fixed once the two escaping state families are given.
There is no variation of the measurement along the extracted sequence. -/
theorem Incoherent.nonlocal_projection (h : Incoherent (𝓝[>] 0) x y)
    (hx : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖x t‖ = 1) (hy : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖y t‖ = 1)
    (ex : Escapes x) (ey : Escapes y) :
    ∃ P : End, IsSelfAdjoint P ∧ P*P = P ∧ ‖P‖ ≤ 1 ∧ ¬ QuasiLocal P ∧
      ∃ r : ℕ → ℝ, StrictAnti r ∧ Tendsto r atTop (𝓝[>] 0) ∧
        Tendsto (fun n => testGap P (x (r n)) (y (r n))) atTop (𝓝 (1/2:ℝ)) := by
  obtain ⟨r,F,hs,hr,hd,hx',hy'⟩ := extract ex ey
  obtain ⟨P,hP,hi,hb,hg⟩ := fixed_on_shells (x:=x ∘ r) (y:=y ∘ r)
    hd (hr.eventually hx) (hr.eventually hy) (h.overlap.comp hr) hx' hy'
  refine ⟨P,hP,hi,hb,?_,r,hs,hr,hg⟩
  intro hp
  have hz : Tendsto (fun n => testGap P (x (r n)) (y (r n))) atTop (𝓝 0) :=
    (h.equal_mixture hx hy hp).comp hr
  exact (by norm_num : (0:ℝ) ≠ 1/2) (tendsto_nhds_unique hz hg)

/-- The required escape is already available for the actual evolved matched
vacua at fixed nonzero times. The two models can have different parameters. -/
theorem state_nonlocal {s c a t s' d b u : ℝ}
    {V : TorusAtlas.Atlas s c} {W : TorusAtlas.Atlas s' d}
    {w : TorusAtlas.Clip.Window V a} {w' : TorusAtlas.Clip.Window W b}
    {ρ σ : TorusQuantum.Width} {β γ : ScaleTT.Frame}
    (hm : Matched s β) (hm' : Matched s' γ)
    (ht : t ≠ 0) (ha : |t| ≤ a) (hu : u ≠ 0) (hb : |u| ≤ b)
    (h : Incoherent (𝓝[>] 0) (fun z => state β ρ w z t) (fun z => state γ σ w' z u)) :
    ∃ P : End, IsSelfAdjoint P ∧ P*P = P ∧ ‖P‖ ≤ 1 ∧ ¬ QuasiLocal P ∧
      ∃ r : ℕ → ℝ, StrictAnti r ∧ Tendsto r atTop (𝓝[>] 0) ∧
        Tendsto (fun n => testGap P (state β ρ w (r n) t) (state γ σ w' (r n) u))
          atTop (𝓝 (1/2:ℝ)) :=
  h.nonlocal_projection (Eventually.of_forall fun _ => unit _ _ _ _ _)
    (Eventually.of_forall fun _ => unit _ _ _ _ _)
    (state_escapes w ρ hm ht ha) (state_escapes w' σ hm' hu hb)

#print axioms Incoherent.nonlocal_projection
#print axioms state_nonlocal

end ADM.Quantum.Osgood.Pair.Central
