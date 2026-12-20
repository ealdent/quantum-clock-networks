import Formal.ClockDensityFour

/-!
Project the column equation at the energy of each band.
The eigenvalue terms cancel. Away from the five roots this
forces the bright component to vanish in the full Hilbert space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Density
open Readout Resonance Register Offset Apparatus Grouped

open Storage Spectrum HiddenBit Stationary Selection
variable {X : Type} [Fintype X]
variable {F K P : Operator X} {e a b t : ℝ}
variable (D : HiddenBit.Block F K P e) (B : Bands K levels) (s : SymmetricOp K)

include s

theorem support (i : Fin 28) (h : B.part i D.bright ≠ 0) :
    i = 24 ∨ ∃ j, i = index j := by
  let t := levels i
  have a := congrArg (B.part i) (D.rule (column t))
  rw [B.acts s,column_equation,map_sub,map_smul,map_smul,map_sub,map_smul,
    map_smul] at a
  have r : (p2 t:ℂ) • B.part i D.bright = 0 := by
    exact (sub_eq_self.mp a.symm)
  have k : p2 t = 0 := by exact_mod_cast (smul_eq_zero.mp r).resolve_right h
  have g := (roots2.1 t).mp k
  rcases g with f|f|f|f|f
  · exact .inr ⟨0,ordered.injective f⟩
  · exact .inr ⟨1,ordered.injective f⟩
  · exact .inr ⟨2,ordered.injective f⟩
  · exact .inr ⟨3,ordered.injective f⟩
  exact .inl (ordered.injective f)

theorem component (i : Fin 28) (h : p2 (levels i) = 0) (q : slope (levels i) ≠ 0) :
    B.part i D.bright = D.component (levels i) := by
  have v := congrArg (B.part i) (D.remainder q)
  rw [map_sub,B.acts s,map_smul,sub_self,map_sub,B.keeps _ _ (D.eigen_at h)] at v
  exact sub_eq_zero.mp v.symm

end ClockNetwork.Density
