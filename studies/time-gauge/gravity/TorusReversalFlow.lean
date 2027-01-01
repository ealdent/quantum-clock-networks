import TorusReversalChart
import TorusReversalMatrix
import TorusReversalBorn
import TorusClipFlow

/-! # Reversal intertwines the full two-time dynamics at opposite rates -/
noncomputable section
namespace ADM.Quantum.Reversal
open TorusSpace Wheeler Filter
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite
open LatticeCharge (Site)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum rate energy op)
open Osgood.Pair.Sample (Hilbert)
open TorusUnitary (Path)

variable {s c a r t : ℝ} {u : Atlas s c} {v : Atlas s (-c)}
  (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (hu : Window u a) (hv : Window v a)

theorem op_reverse (hr : |r-s| ≤ a) (y : Hilbert) :
    op b ρ hv hr (J y) = J (op b ρ hu hr y) :=
  physical_reverse (TorusAtlas.Clip.symbol_measurable b ρ hu hr b.unit)
    (TorusAtlas.Clip.global_bound b ρ hu hr b.unit)
    (TorusAtlas.Clip.symbol_measurable b ρ hv hr b.unit)
    (TorusAtlas.Clip.global_bound b ρ hv hr b.unit)
    (TorusAtlas.Clip.invariant b ρ hu hr) (TorusAtlas.Clip.invariant b ρ hv hr)
    (symbol_reverse b ρ hu hv b.unit r hr) y

/-- Any bounded, translation-invariant anti-Wick effect with a reversal-even
symbol is itself even. This needs no regularity in the spatial modes. -/
theorem mirror_physical {f : (AllMode → ℂ) → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C)
    (hi : ∀ j : I, AntiWick.Invariant (AntiWick.Infinite.component j) f)
    (ht : ∀ z, f (tau z) = f z) :
    mirror (physical f hf hC hi) = physical f hf hC hi := by
  apply ContinuousLinearMap.ext
  intro x
  rw [mirror_apply,← physical_reverse hf hC hf hC hi hi ht,J_J]

/-- In particular the whole class of bounded position-only probes. -/
theorem mirror_position {f : (AllMode → ℂ) → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C)
    (hi : ∀ j : I, AntiWick.Invariant (AntiWick.Infinite.component j) f)
    (m : ℝ) (F : TorusAtlas.Clip.Slots → ℝ)
    (h : ∀ z, f z = F (TorusAtlas.Clip.rawQ b ρ m z)) :
    mirror (physical f hf hC hi) = physical f hf hC hi := by
  refine mirror_physical hf hC hi (fun z => ?_)
  rw [h,rawQ_reverse,h]

/-- Both paths are held fixed beyond the common window. The intertwining
does not require the derivative of the clamp. -/
theorem energy_reverse (r : ℝ) (y : Hilbert) :
    (continuum b ρ hv).H r (J y) = J ((continuum b ρ hu).H r y) :=
  op_reverse b ρ hu hv (TorusAtlas.Clip.time_mem hu.pos s r) y

theorem rate_reverse (c : ℝ) : rate b (-c) = -rate b c := by
  rw [rate,rate,div_neg,neg_div]

theorem evolve_intertwine (A B : Path Hilbert) (h : ∀ r y, B.H r (J y) = J (A.H r y))
    (κ r t : ℝ) (y : Hilbert) : B.U (-κ) r t (J y) = J (A.U κ r t y) := by
  have hp : B.Solves (-κ) Set.univ (fun x => J (A.U κ r x y)) := by
    intro x _
    have hd := J.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      (A.U_solves κ r y x (Set.mem_univ x))
    change HasDerivAt (fun v => J (A.U κ r v y)) (J (A.generator κ x (A.U κ r x y))) x at hd
    rw [Path.generator_apply,J_smul,map_mul,Complex.conj_neg_I,Complex.conj_ofReal] at hd
    rw [Path.generator_apply,h,Complex.ofReal_neg,neg_mul_neg]
    exact hd
  simpa only [Path.U_self,ContinuousLinearMap.one_apply] using B.U_unique (-κ) r t hp

theorem evolve_reverse (r t : ℝ) (y : Hilbert) :
    (continuum b ρ hv).evolve (rate b (-c)) r t (J y) =
      J ((continuum b ρ hu).evolve (rate b c) r t y) := by
  rw [rate_reverse]
  exact evolve_intertwine _ _ (energy_reverse b ρ hu hv) _ _ _ y

#print axioms op_reverse
#print axioms mirror_position
#print axioms energy_reverse
#print axioms evolve_intertwine
#print axioms evolve_reverse
end ADM.Quantum.Reversal
