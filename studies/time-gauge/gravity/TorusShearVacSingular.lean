import TorusShearVacTrap

/-! # The shear vacuum jet cannot converge with its Euler derivative at the turn -/
noncomputable section
namespace ADM.Quantum.TorusShearVac
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open TorusQuantum (Width Mode Occ)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

open TorusQuantum (kernel shearQ shearP wavePhase radial)
open ScaleTT (Frame)
variable {S : Finset Site} {c s r x y : ℝ}

variable (b : Frame) (ρ : Width)

variable (u : TorusModuli.Chart S s c) (h : Inside s u.t ((r,0,0) : Input S))

def traceC (z : Phase (Mode S)) : ℂ :=
  ↑(tracePart u r (X b ρ z) (Y b ρ z))

private theorem read_trace {v d : ℂ}
    (hf : Reads (leg S,true) (origin r) (turn b ρ) (TorusQuantum.kernel b ρ u) v d) :
    ∃ a m, Reads (leg S,true) (origin r) (turn b ρ) (traceC (r:=r) b ρ u) a m := by
  have hH := line_reads b ρ u hf
  have hxy := (read_X b ρ S r).mul (read_Y b ρ S r)
  have ht := ((hH.scale (2/(c:ℂ))).sub (hxy.scale 2)).scale (1/3)
  refine ⟨_,_,ht.congr (Eventually.of_forall fun z => ?_)⟩
  dsimp only [traceC]
  rw [tracePart_eq]
  push_cast
  ring

include h in
theorem line_inside :
    ∀ᶠ z : Phase (Mode S) in 𝓝 (origin r),
      Inside s u.t (line S r (X b ρ z) (Y b ρ z)) := by
  have hc := ((TorusQuantum.decode b ρ S).continuous.comp (plane_smooth (leg S) r).continuous).tendsto
    (origin r)
  rw [Function.comp_apply,plane_origin,TorusQuantum.decode_origin] at hc
  filter_upwards [hc.eventually h.nhds] with z hz
  rwa [Function.comp_apply,decode_plane] at hz

include h in
theorem no_read {v d : ℂ} :
    ¬ Reads (leg S,true) (origin r) (turn b ρ) (TorusQuantum.kernel b ρ u) v d := by
  intro hf
  obtain ⟨a,m,ht⟩ := read_trace b ρ u hf
  apply obstruction (Complex.ofReal_ne_zero.mpr (coupling_ne u.branch r)) (target_ne ρ)
    (read_X b ρ S r) (read_Y b ρ S r) ht
  filter_upwards [line_inside b ρ u h] with z hz
  dsimp only [traceC]
  rw [kinC_real,trC_real]
  have hv := congrArg Complex.ofReal (squared u hz)
  push_cast at hv
  rw [hv,mul_assoc]

include h in
theorem kernel_regular : Smooth (TorusQuantum.kernel b ρ u) (origin r) := by
  have ht := (TorusQuantum.decode b ρ S).continuous.tendsto (origin r)
  rw [TorusQuantum.decode_origin] at ht
  exact (ht.eventually h.nhds).mono fun _ hz => TorusQuantum.kernel_smooth b ρ u hz

include h in
theorem singular :
    let a := coef (leg S,true) (origin r) (turn b ρ) (TorusQuantum.kernel b ρ u)
    ¬ (Summable a ∧ Summable (fun n : ℕ => (n:ℂ) * a n)) := by
  rintro a ⟨ha,hb⟩
  exact no_read b ρ u h ⟨kernel_regular b ρ u h,ha.hasSum,hb.hasSum⟩

#print axioms no_read
#print axioms singular

end ADM.Quantum.TorusShearVac
