import TorusOrbitBoundTransfer

/-! # Physical propagation without a limiting derivative -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

open TorusAtlas (cutoff weaken)
open TorusAtlas.Clip (data time time_mem)
open TorusQuantum (modeIn)
open AntiWick.Infinite (law operator operator_strong operator_distance)
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)} {M : ℝ}

variable {ι : Type} {L : Filter ι} {b₀ : ι → ScaleTT.Frame}
  {v : ι → ↥neutral} {Y : ℝ → ℝ}


theorem Barrier.propagate (p : Barrier T D C β ρ w F)
    (ht : 0 ≤ T) (hb : ∀ j, (b₀ j).width = β.width)
    (hh : Tendsto (fun j => (b₀ j).hbar) L (𝓝 0))
    (hn : ∀ᶠ j in L, ‖v j‖ ≤ 1)
    (hi : Tendsto (fun j => expect ((F 0).dilate (b₀ j).unit).act (v j)) L (𝓝 0)) :
    UniformZero L T (fun j => observed (b₀ j) ρ w F (v j)) := by
  refine witness_limit p.scale p.constant ht ?_ ?_ hh ?_
  · filter_upwards [hn] with j hj t h
    have hv : ‖fockPath (b₀ j) ρ w (v j) t‖ ≤ 1 := by
      change ‖clockU (b₀ j) ρ w t (v j)‖ ≤ 1
      rwa [LinearIsometryEquiv.norm_map]
    change 0 ≤ ((F t).dilate (b₀ j).unit).expect (fockPath (b₀ j) ρ w (v j) t)
    rw [← Probe.mean _ hv]
    exact (husimi _ hv).positive (fun z => p.nonneg t h ((b₀ j).unit • z))
  · apply hi.congr'
    refine Eventually.of_forall fun j => ?_
    simp only [observed,clockU,add_zero]
    rw [(TorusAtlas.Clip.continuum (b₀ j) ρ w).evolve_self]
  · intro ε he
    obtain ⟨R,B,h⟩ := p.trials ε he
    obtain ⟨m,hm,hM⟩ := h.witness p.constant he.le
    refine ⟨m,hn.mono fun j hj => ⟨add_nonneg he.le
      (mul_nonneg hm (b₀ j).hbar_pos.le),_,_,hM (b₀ j) (hb j) (v j) hj⟩⟩

theorem Barrier.readout (p : Barrier T D C β ρ w F) (r : Reading T F U Y)
    (ht : 0 ≤ T) (hb : ∀ j, (b₀ j).width = β.width)
    (hh : Tendsto (fun j => (b₀ j).hbar) L (𝓝 0))
    (hn : ∀ᶠ j in L, ‖v j‖ ≤ 1)
    (hi : Tendsto (fun j => expect ((F 0).dilate (b₀ j).unit).act (v j)) L (𝓝 0)) :
    UniformZero L T (fun j t =>
      ‖(clockU (b₀ j) ρ w t).symm
         (((U t).dilate (b₀ j).unit).act (clockU (b₀ j) ρ w t (v j))) - (Y t:ℂ) • v j‖) := by
  obtain ⟨M,hM⟩ := r.bounded
  have h := quantum_readout (v:=fun j => fockPath (b₀ j) ρ w (v j))
    (F:=fun j t => ((F t).dilate (b₀ j).unit).toProbe)
    (U:=fun j t => ((U t).dilate (b₀ j).unit).toProbe)
    (M:=M) (a:=fun _ => Y) (p.propagate ht hb hh hn hi)
  have h' := h (by
    filter_upwards [hn] with j hj t hj'
    refine ⟨?_,fun z => p.nonneg t hj' ((b₀ j).unit • z),fun z => hM t hj' ((b₀ j).unit • z)⟩
    change ‖clockU (b₀ j) ρ w t (v j)‖ ≤ 1
    rwa [LinearIsometryEquiv.norm_map]) (by
      intro ε he
      obtain ⟨δ,hd,hδ⟩ := r.localize ε he
      exact ⟨δ,hd,Eventually.of_forall fun j t h z => hδ t h ((b₀ j).unit • z)⟩)
  intro ε he
  filter_upwards [h' ε he] with j hj t ht'
  rw [← (clockU (b₀ j) ρ w t).norm_map,map_sub,map_smul,LinearIsometryEquiv.apply_symm_apply]
  exact hj t ht'

#print axioms Barrier.propagate
#print axioms Barrier.readout
end ADM.Quantum.Osgood
