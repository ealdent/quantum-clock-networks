import TorusParityTransport

/-! # Flipping a single site carries a localized packet to the opposite corner -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveParity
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

open InsideWave Short WaveRead AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open MeasureTheory AntiWick.Infinite
open AntiWick (turn character)
open scoped ENNReal

theorem flip_localized (k : Site) {α : Labels} {ψ : ℝ → ↥neutral} (hp : Localized α ψ) :
    Localized (flip k α) (fun h => parity k (ψ h)) := by
  refine ⟨fun h hh => ((parity k).norm_map _).trans (hp.unit h hh),?_⟩
  intro U hu η he
  filter_upwards [hp.control (flip k ⁻¹' U) ((flip_cont k).continuousAt hu) _ he]
    with h hg f hf hb hi hn hz
  rw [transport]
  refine hg _ _ _ (fun j => flip_inv k (hi j)) (fun y => hn (flip k y)) ?_
  intro y hy
  apply hz
  rw [← flip_scale]
  exact hy

theorem flipped_vacuum (k : Site) : parity k vacuum = vacuum := by
  apply Subtype.ext
  apply lp.ext
  funext μ
  rw [entry]
  by_cases h : vacuum.val μ = 0
  · rw [h,mul_zero]
  rw [vacuum_support h]
  simp [sign,occupied]

theorem flipped_clean (k : Site) {R : Finset AllMode} {h C : ℝ} {x : ↥neutral}
    (hx : Clean R h C x) : Clean R h C (parity k x) := by
  obtain ⟨F,hF⟩ := hx.1.1
  refine ⟨⟨⟨F,fun μ hμ => ?_⟩,fun μ hμ => ?_⟩,?_⟩
  · rw [entry,hF _ hμ,mul_zero]
  · exact hx.1.2 μ (fun he => hμ (by rw [entry,he,mul_zero]))
  · rw [← symmetric,flipped_vacuum,hx.2]

theorem flipped_label (t : Triad i j k) (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (d : ℝ) :
    flip k (cornerLabel b ρ i j k d low) = cornerLabel b ρ i j k d high := by
  obtain ⟨hij,hik,hjk⟩ := t.distinct
  let X (z : ℝ) := InsideWave.label b ρ i j k d 1 1 z
  change flip k (X (-1)) = X 1
  funext m
  rcases m with g|⟨l,e⟩
  · simp only [X,flip,turn,label_shear,mul_zero]
  simp only [X,flip,turn,flip_phase]
  by_cases hl : l = k
  · subst l
    rw [if_pos rfl]
    cases e <;> apply Complex.ext <;>
      simp [InsideWave.label,Chart.canonical_eq,encode,qr,Clip.pi,position,momentum hij,
        hik.symm,hjk.symm] <;> ring
  rw [if_neg hl,one_mul]
  cases e <;> apply Complex.ext <;>
    simp [InsideWave.label,Chart.canonical_eq,encode,qr,Clip.pi,position,hl,momentum hij]

#print axioms flip_localized
#print axioms flipped_clean
#print axioms flipped_label

end ADM.Quantum.TorusAtlas.Clip.WaveParity
