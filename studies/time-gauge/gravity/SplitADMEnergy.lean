import SplitADMPath

/-! The full polynomial density, differentiated along a simultaneous
metric and momentum variation at an arbitrary admissible base metric. -/

noncomputable section
namespace ADM.SplitADM
open SplitLimit TorusSpace Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Quantum

def kinJet (G : Metric chart) (P T Y : Tensor R) : Jet R :=
  let a := jetT G.q (both G.q T)
  let b := jetT P Y
  let tau := jetPair a b
  jetPair b (actJ a (actJ b (transpose a))) - (half R,0) ⋆ tau ⋆ tau

private theorem jet_mul_zero (a : Jet R) : a ⋆ (0,0) = (0,0) := by
  simp [jetMul]

private theorem jet_neg (a b : Jet R) : a ⋆ (-b) = -(a ⋆ b) := by
  apply Prod.ext <;> simp only [jetMul, Prod.fst_neg, Prod.snd_neg] <;> ring

theorem vacuum_jet (G : Metric chart) (P : Tensor R) (hP : Sym P) (T Y : Tensor R) :
    G.energyJet (vac P hP) (minimal 0) T Y 0 0 =
      (G.w,G.dw T) ⋆ kinJet G P T Y - (G.v,G.dv T) ⋆ ricJet G T := by
  have ho : jetPair (jetT G.b (-T))
      (outerJ (fun i => jetD chart i (0,0)) (fun i => jetD chart i (0,0))) = (0,0) := by
    simp [jetPair, outerJ, jetD, jetMul]
  have hz : (0,0) + ((0,0) : Jet R) = (0,0) := add_zero _
  have hn (u : Jet R) : ((0,0) : Jet R) - u = -u := zero_sub _
  have hp (u : Jet R) : u + (0,0) = u := add_zero _
  simp only [Metric.energyJet, minimal, vac, constR, map_zero, mul_zero, jet_mul_zero, ho, hz,
    hn, hp, jet_neg, sub_eq_add_neg, kinJet, ricJet, half]

theorem kin_track (G : Metric chart) (P T Y : Tensor R) :
    Tracks (fun t : ℝ =>
      let a := G.q + t • both G.q T
      let b := P + t • Y
      pair b (both a b) - half R * pair a b ^ 2) (kinJet G P T Y) := by
  have ha := TracksT.line G.q (both G.q T)
  have hb := TracksT.line P Y
  have ht := ha.pair hb
  have hl := hb.pair (ha.act (hb.act ha.transpose))
  refine (hl.sub (((Tracks.const (half R)).mul ht).mul ht)).congr ?_
  exact Eventually.of_forall fun t => by simp only [both_act, pow_two, mul_assoc]

def densityJet (G : Metric chart) (P : Tensor R) (hP : Sym P) (T Y : Tensor R) : Jet R :=
  (G.v ^ 5, 5 * G.v ^ 4 * G.dv T) ⋆ G.energyJet (vac P hP) (minimal 0) T Y 0 0

theorem density_track (z : Q) (P : Tensor R) (hP : Sym P) {T : Tensor R} (hT : Sym T)
    (Y : Tensor R) (hY : Sym Y) :
    Tracks (fun t : ℝ => density chart ((g z).q + t • both (g z).q T) (P + t • Y))
      (densityJet (g z) P hP T Y) := by
  rw [densityJet, vacuum_jet]
  have hv := path_volume z hT
  have hu := (path_inverse_volume z hT).mul (kin_track (g z) P T Y)
  refine (hv.fifth.mul (hu.sub (hv.mul (path_ricci z hT)))).congr ?_
  filter_upwards [path_line z hT] with t ht
  have hs : Sym (P + t • Y) := by
    intro i j
    simp only [Pi.add_apply, Pi.smul_apply, hP i j, hY i j]
  rw [← ht, density_metric _ (g_square _) _ hs, vacuum_energy]

def rate (G : Metric chart) (P : Tensor R) (hP : Sym P) (T Y : Tensor R) :=
  G.v ^ 5 * (G.energyJet (vac P hP) (minimal 0) T Y 0 0).2 +
    5 * G.v ^ 4 * G.dv T * G.energy (vac P hP) (minimal 0)

theorem density_derivative (z : Q) (P : Tensor R) (hP : Sym P) {T : Tensor R} (hT : Sym T)
    (Y : Tensor R) (hY : Sym Y) (f : R) :
    HasDerivAt (fun t : ℝ => avg (f * density chart
      ((g z).q + t • both (g z).q T) (P + t • Y))) (avg (f * rate (g z) P hP T Y)) 0 := by
  have hu := ((Tracks.const f).mul (density_track z P hP hT Y hY)).average
  simpa only [rate, densityJet, jetMul, Metric.energy_expansion, zero_mul, zero_add,
    add_comm] using hu

#print axioms vacuum_jet
#print axioms kin_track
#print axioms density_track
#print axioms density_derivative

end ADM.SplitADM
