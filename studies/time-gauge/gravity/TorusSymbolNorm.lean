import TorusParticleCap

/-! # Exact classical norm on all labels, including those with nonzero limiting charge -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.SymbolTest
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open TorusAtlas (Coord Atlas Ball State)
open LatticeAtlas (envelope coefficient)
open Charge (wave axis_le_wave)
open Cost (weight_sum envelope_pair)
open Chart (canonical)
variable {s c t : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

variable (f : Labels → ℝ) (hf : Continuous f) {C : ℝ}
    (hb : ∀ y, |f y| ≤ C) (hi : ∀ j : I, Invariant (component j) f)

theorem lower (a : Labels) {r : ℝ} (hr : r < |f a|) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), r < ‖observable f hf.measurable hb hi h‖ := by
  obtain ⟨ψ,hp⟩ := exists_localized a
  have hz := hp.limit f hf.measurable hb hi (hf.continuousAt)
  filter_upwards [self_mem_nhdsWithin,hz.eventually (gt_mem_nhds (sub_pos.mpr hr))] with h hh he
  let A := observable f hf.measurable hb hi h
  have h2 := norm_sub_norm_le ((f a:ℂ) • ψ h) (A (ψ h))
  rw [norm_sub_rev,norm_smul,Complex.norm_real,Real.norm_eq_abs,hp.unit h hh,mul_one] at h2
  have hu := A.le_opNorm (ψ h)
  rw [hp.unit h hh,mul_one] at hu
  exact lt_of_lt_of_le (by linarith only [he,h2] : r < ‖A (ψ h)‖) hu

def size (f : Labels → ℝ) := ⨆ z, |f z|

theorem norm_limit :
    Tendsto (fun h => ‖observable f hf.measurable hb hi h‖) (𝓝[>] 0) (𝓝 (size f)) := by
  have hbound : BddAbove (Set.range fun z => |f z|) := ⟨C,by rintro _ ⟨y,rfl⟩; exact hb y⟩
  have hu : ∀ z, |f z| ≤ size f := fun z => le_ciSup hbound z
  apply tendsto_order.2
  constructor
  · intro r hr
    obtain ⟨z,hz⟩ := exists_lt_of_lt_ciSup hr
    exact lower f hf hb hi z hz
  intro r hr
  refine Eventually.of_forall fun h => lt_of_le_of_lt ?_ hr
  exact physical_norm (scaled f h) (scaled_measurable hf.measurable h)
    (scaled_bound hu h) (scaled_invariant hi h)

#print axioms lower
#print axioms norm_limit

end ADM.Quantum.AntiWick.Infinite.Packet.SymbolTest
