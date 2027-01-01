import TorusShortSection

/-! # A single modulus for every spatial truncation and every choice of Planck scale -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}
open AntiWick.Infinite.Packet.Chart (canonical canonical_eq unitFrame quantumFrame scaled_op
  scaled_symbol rawQ_scale rawP_scale)
open Homogeneous (datum datum_eq)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : Window u a)

open AntiWick.Infinite (physical_distance)

theorem section_eq (b' : ScaleTT.Frame) (S : Finset Site) {r : ℝ} (hr : |r-s| ≤ a) :
    finite b' ρ ha S r = sectionOp b' ρ ha S hr := by
  unfold finite
  congr 1
  exact time_eq hr

theorem stable (J : ℝ → Section) : Stable (choosePath b ρ ha J) s := by
  intro ε he
  obtain ⟨δ,hd,hg⟩ := ha.modulus he
  refine ⟨min δ a,lt_min hd ha.pos,?_⟩
  intro h _ v hv
  obtain ⟨ht,hr⟩ := lt_min_iff.mp hv
  have hs : |s-s| ≤ a := by simpa using ha.pos.le
  rw [← Real.dist_eq] at ht
  let b' := frame b h
  unfold choosePath
  cases J h with
  | none =>
    change ‖energy b' ρ ha v - energy b' ρ ha s‖ ≤ ε
    rw [energy_eq _ _ _ hr.le,energy_eq _ _ _ hs]
    apply physical_distance
    intro z
    exact (hg v s hr.le hs ht _ _ (norm_bound ha.pos (rawQ b' ρ b'.unit z))
      (norm_bound ha.pos (rawP b' ρ b'.unit z))).le
  | some S =>
    change ‖finite b' ρ ha S v - finite b' ρ ha S s‖ ≤ ε
    rw [section_eq _ _ _ _ hr.le,section_eq _ _ _ _ hs]
    apply physical_distance
    intro z
    let d := data b' ρ ha.pos b'.unit s z
    have hm := domain_iff.mp (cutoff_mem S (data_mem b' ρ ha.pos hs b'.unit z))
    have hx : ‖(cutoff S d).2.1‖ ≤ a := by rw [Prod.norm_def,max_le_iff]; exact hm.2.1
    have hp : ‖(cutoff S d).2.2‖ ≤ a := by rw [Prod.norm_def,max_le_iff]; exact hm.2.2
    exact (hg _ _ hr.le hs ht _ _ hx hp).le

theorem sample_eq (J : ℝ → Section) {h : ℝ} (hh : 0 < h) :
    (choosePath b ρ ha J h).H s =
      AntiWick.Infinite.Packet.observable (sample b ρ ha (J h)) (sample_meas b ρ ha _)
        (sample_bd b ρ ha _) (sample_inv b ρ ha _) h := by
  have hs : |s-s| ≤ a := by simpa using ha.pos.le
  unfold choosePath
  rw [frame_eq _ hh]
  cases J h with
  | none =>
    exact (energy_eq _ _ _ hs).trans (scaled_op b ρ ha hh hs)
  | some S =>
    change finite (quantumFrame b hh) ρ ha S s = _
    rw [section_eq _ _ _ _ hs]
    unfold sectionOp AntiWick.Infinite.Packet.observable
    congr 1
    funext z
    change u.H (cutoff S (data b ρ ha.pos (Real.sqrt h) s z)) =
      u.H (cutoff S (data b ρ ha.pos 1 s (Real.sqrt h • z)))
    rw [data,data,rawQ_scale,rawP_scale]

#print axioms stable
#print axioms sample_eq

end ADM.Quantum.TorusAtlas.Clip.Short
