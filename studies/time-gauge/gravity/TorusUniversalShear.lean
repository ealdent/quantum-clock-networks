import TorusClipIdentity
import TorusAtlasCompare
import TorusResponseExpansion
import TorusAtlasUnits

/-! # The exact Hamiltonian has a strictly positive shear momentum Hessian at the origin -/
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

open LatticeLift LatticeReduced
open TorusModuli (Input Hom ray)
variable {S : Finset Site}

def direction (g : Fin 5) : State := (0,0,shearUnit g)

def shear (S : Finset Site) (g : Fin 5) : TorusModuli.Coord S := (Pi.single g 1,0)

theorem move (g : Fin 5) (s t : ℝ) (S : Finset Site) :
    includeFinite S (ray s 0 (shear S g) t) = (s,0,0) + t • direction g := by
  simp [includeFinite_apply,ray,shear,direction,shearUnit,Prod.smul_mk,Prod.mk_add_mk]

theorem shell (S : Finset Site) (s : ℝ) (g : Fin 5) :
    quadratic s (TorusModuli.field (0 : TorusModuli.Coord S)) (TorusModuli.field (shear S g)) -
      quadratic s (TorusModuli.field (0 : TorusModuli.Coord S)) (TorusModuli.field (0 : TorusModuli.Coord S)) =
        Real.exp (-(3*s)) := by
  have h : TorusModuli.field (shear S g) = TorusModuli.basis g := TorusModuli.field_hom _
  rw [quadratic,quadratic,h,TorusModuli.field_zero,dual,dual,smul_zero,zero_pair,map_zero,
    pair_rate,pair_comm,pair_rate,map_smul,map_smul,TorusModuli.basis_pair,if_pos rfl,
    smul_eq_mul,smul_eq_mul]
  rw [show -(3*s) = s+(-(2*s)) + (-(2*s)) by ring,Real.exp_add,Real.exp_add]
  ring


theorem contribution (S : Finset Site) (v : TorusModuli.Chart S s c) (g : Fin 5) :
    Tendsto (fun t : ℝ => (v.H (ray s 0 (shear S g) t) - v.H (s,0,0))/t^2)
      (𝓝[≠] 0) (𝓝 (Real.exp (-(3*s)))) := by
  have h := (v.quadratic_limit v.near.self_of_nhds 0 (shear S g)).sub
    (v.quadratic_limit v.near.self_of_nhds 0 0)
  rw [shell] at h
  exact h.congr fun t => by simp [ray,sub_div]

theorem kinetic (u : Atlas s c) (g : Fin 5) :
    Tendsto (fun t : ℝ => (u.H ((s,0,0) + t • direction g) - u.H (s,0,0))/t^2)
      (𝓝[≠] 0) (𝓝 (Real.exp (-(3*s)))) := by
  let S : Finset Site := ∅
  obtain ⟨v⟩ := TorusModuli.chart_exists S s u.branch
  have e : ∀ᶠ t in 𝓝 (0:ℝ), u.H ((s,0,0) + t • direction g) = v.H (ray s 0 (shear S g) t) := by
    have h : Tendsto (fun t : ℝ => ((s,0,0) : State) + t • direction g) (𝓝 0) (𝓝 (s,0,0)) := by
      simpa using (show Continuous (fun t : ℝ => ((s,0,0) : State) + t • direction g)
        from by fun_prop).tendsto 0
    filter_upwards [h.eventually u.near, v.near.self_of_nhds.ray 0 (shear S g)] with t hu hv
    rw [← move g s t S] at hu ⊢
    exact (u.restriction v hu hv).2.2.2
  have h0 : u.H (s,0,0) = v.H (s,0,0) := by simpa using e.self_of_nhds
  refine (contribution S v g).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds e] with t ht
  rw [ht,h0]

#print axioms kinetic
#print axioms move
#print axioms shell

end ADM.Quantum.TorusAtlas.Clip.Universal
