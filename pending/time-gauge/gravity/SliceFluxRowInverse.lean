import SliceFluxRowLinear

/-! # Differentiating the inverse at every spatial order without differentiating a series -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
variable {F : ℝ → Data} {G : Data}
variable {U : ℝ → R} {M : R}

theorem Rows.symbol (hf : Rows F G) (hu : JetVariation U M) :
    Rows (fun s => pencil (normal (U s)) (F s))
      (pencil (normal M) (F 0) + pencil (normal (U 0)) G) := by
  have hv := Rows.sum Finset.univ
    (fun s i => chart.d i (U s) • K i (F s))
    (fun i => chart.d i M • K i (F 0) + chart.d i (U 0) • K i G)
    (fun i _ => (hf.linear (K i)).smul (hu.d i))
  simpa only [← sum_pencil,normal,Finset.sum_add_distrib] using hv

theorem Rows.gated (hf : Rows F G) (hu : JetVariation U M) :
    Rows (fun s => gate (U s) (F s))
      (gate (U 0) G - pencil (normal M) (F 0)) := by
  rw [gate_apply,sub_right_comm,← sub_add_eq_sub_sub]
  exact hf.sub (hf.symbol hu)

theorem margin_jet (hu : JetVariation U M) (h : Spacelike (U 0)) :
    ∃ m, JetVariation (fun s => marginAt (U s)) m := by
  have ha := ProperNormal.invRoot_jet h hu
  refine ⟨_,(ha.mul ha).congr ?_⟩
  filter_upwards [ProperNormal.jet_space h hu] with s hs
  rw [← sq,ProperNormal.invRoot_sq hs,marginAt_eq hs]

theorem Rows.inverse (hf : Rows F G) (hu : JetVariation U M) (h : Spacelike (U 0)) :
    Rows (fun s => inverseAt (U s) (F s)) (invRate (U 0) M (F 0) G) := by
  obtain ⟨m,hm⟩ := margin_jet hu h
  have hp := hf.symbol hu
  have hex : ∃ H, Rows (fun s => inverseAt (U s) (F s)) H := by
    refine ⟨_,(hf.add ((hp.add (hp.symbol hu)).smul hm)).congr ?_⟩
    filter_upwards [ProperNormal.jet_space h hu] with s hs
    rw [marginAt_eq hs,inverseAt_eq hs]
    rfl
  obtain ⟨H,hH⟩ := hex
  have hv := ((hH.gated hu).congr (U:=F) (by
    filter_upwards [ProperNormal.jet_space h hu] with s hs
    rw [inverseAt_eq hs,gate_solve])).unique hf
  have he : H = invRate (U 0) M (F 0) G := by
    apply gate_injective h
    rw [invRate,inverseAt_eq h,gate_solve]
    exact sub_eq_iff_eq_add.mp hv
  exact he ▸ hH
#print axioms Rows.symbol
#print axioms Rows.gated
#print axioms margin_jet
#print axioms Rows.inverse

end ADM.Slice.GraphFlux
