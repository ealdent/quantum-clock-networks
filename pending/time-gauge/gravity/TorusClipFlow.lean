import TorusClipPath
import TorusUnitary

/-! # Uniformly convergent exact unitary dynamics on the physical space -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

open AntiWick.Infinite (neutral)
open TorusUnitary (Path)
variable (ha : Window u a)

def continuum (ha : Window u a) : Path ↥neutral :=
  ⟨energy b ρ ha,energy_continuous b ρ ha,fun r => selfAdjoint b ρ ha (time_mem ha.pos s r)⟩

def cylinder (ha : Window u a) (S : Finset Site) : Path ↥neutral :=
  ⟨finite b ρ ha S,finite_continuous b ρ ha S,
    fun r => section_selfAdjoint b ρ ha S (time_mem ha.pos s r)⟩

def rate (c : ℝ) := (-4/c)/b.hbar

theorem rate_ne (hc : c ≠ 0) : rate b c ≠ 0 :=
  div_ne_zero (div_ne_zero (by norm_num) hc) b.hbar_pos.ne'

theorem schrodinger (v : ↥neutral) (r t : ℝ) (ht : |t-s| ≤ a) :
    Complex.I • deriv (fun l => (continuum b ρ ha).evolve (rate b c) r l v) t =
      (rate b c : ℂ) • op b ρ ha ht ((continuum b ρ ha).evolve (rate b c) r t v) := by
  rw [TorusUnitary.Path.schrodinger]
  rw [← energy_eq b ρ ha ht]
  rfl

theorem uniform_graph (l h : ℝ) :
    ∀ ε > 0, ∀ᶠ S in atTop, ∀ r ∈ Icc l h, ∀ t ∈ Icc l h,
      ‖(cylinder b ρ ha S).U (rate b c) r t - (continuum b ρ ha).U (rate b c) r t‖ +
      ‖deriv ((cylinder b ρ ha S).U (rate b c) r) t -
        deriv ((continuum b ρ ha).U (rate b c) r) t‖ < ε := by
  refine (continuum b ρ ha).uniform_graph (rate b c) (cylinder b ρ ha) ?_
  intro ε hε
  filter_upwards [energy_limit ha ε hε] with S hS t _
  exact hS b ρ t

#print axioms rate_ne
#print axioms schrodinger
#print axioms uniform_graph

end ADM.Quantum.TorusAtlas.Clip
