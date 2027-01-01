import TorusWaveReadCorrection

/-! # A common physical preparation for every continuation retaining the three waves -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveRead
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

open InsideWave Short AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open TorusRead (balanced balanced_unit)
variable {α β : Labels} {p q : ℝ → ↥neutral} {R : Finset AllMode} {C : ℝ}

theorem Arms.detectors (h : Arms α β R C p q) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z : ℂ, ‖z‖ = 1 →
      Clean R t C (detector p q z t) ∧ ‖detector p q z t‖ = 1 := by
  filter_upwards [h.finite,self_mem_nhdsWithin] with t hf ht z hz
  exact ⟨hf.1.linear hf.2 _ z,balanced_unit (h.left.unit _ ht) (h.right.unit _ ht)
    (h.orth _ ht) hz⟩

theorem packet_at (t : Test u a i j k d) (w : Corner)
    (hc : power (cornerLabel b ρ i j k d w) < C) :
    ∃ p, Arm (cornerLabel b ρ i j k d w) (circular i j k) C p := by
  have v := t.at_corner b ρ w
  have hs : ∀ i' : AllMode, i' ∉ circular i j k → cornerLabel b ρ i j k d w i' = 0 := by
    intro i' h
    by_contra hn
    apply h
    rw [← Finset.mem_coe,← v.support]
    exact hn
  obtain ⟨p,hp,hv,ho,hf,he⟩ := exists_capped_packet (circular i j k)
    (cornerLabel b ρ i j k d w) v.balanced v.ne hs C hc
  refine ⟨p,hp,fun h _ => ho h,?_⟩
  filter_upwards [he] with h hd
  exact ⟨⟨hf h,fun μ hμ => ⟨hd μ hμ,(hv h μ hμ).2⟩⟩,ho h⟩

def price (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (i j k : Site) (d : ℝ) :=
  max (power (cornerLabel b ρ i j k d low)) (power (cornerLabel b ρ i j k d high))

abbrev Probe (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (i j k : Site) (d C : ℝ) :=
  Arms (cornerLabel b ρ i j k d low) (cornerLabel b ρ i j k d high) (circular i j k) C

theorem prepare (t : Test u a i j k d) (hc : price b ρ i j k d < C) :
    ∃ p q, Probe b ρ i j k d C p q := by
  obtain ⟨hl,hh⟩ := max_lt_iff.mp hc
  obtain ⟨p,hp⟩ := packet_at t low hl
  obtain ⟨q,hq⟩ := packet_at t high hh
  have hm : ∀ᶠ _h in 𝓝[>] (0:ℝ), Covers i j k none := Eventually.of_forall (by simp [Covers])
  have hc' := t.center b ρ (fun _ => none) hm
  have ho := almost_orthogonal (hc' low) (hc' high) hp.localizes hq.localizes
    (distinct_energies t)
  exact ⟨p,_,correction hp hq ho⟩

#print axioms Arms.detectors
#print axioms packet_at
#print axioms prepare

end ADM.Quantum.TorusAtlas.Clip.WaveRead
