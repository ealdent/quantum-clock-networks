import TorusParityPacket

/-! # Charge neutrality locks all three parities together on the prepared subspace -/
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

theorem char_cons (w : AllMode → ℝ) (v : ℝ) (m : AllMode) (μ : AllOcc) :
    character w v (m ::ₘ μ) = Bargmann.phase w v m * character w v μ := by
  rw [character,Multiset.map_cons,Multiset.sum_cons,mul_add,Complex.ofReal_add,
    add_mul,Complex.exp_add]
  rfl

theorem auxiliary (j k : Site) {w : AllMode → ℝ} {v : ℝ} (μ : AllOcc)
    (hs : ∀ m ∈ μ, Bargmann.phase (mark k) Real.pi m =
      Bargmann.phase (mark j) Real.pi m * Bargmann.phase w v m) :
    sign k μ = sign j μ * character w v μ := by
  rw [← sign_eq,← sign_eq]
  induction μ using Multiset.induction_on with
  | empty => simp [character]
  | cons m μ ih =>
    rw [char_cons,char_cons,char_cons,hs m (by simp),ih (fun l hl => hs l (by simp [hl]))]
    ring

theorem sign_locked (j k : Site) (m : I) (v : ℝ) (μ : AllOcc)
    (hn : AntiWick.Infinite.momentum μ = 0)
    (hs : ∀ l ∈ μ, Bargmann.phase (mark k) Real.pi l =
      Bargmann.phase (mark j) Real.pi l * Bargmann.phase (AntiWick.Infinite.component m) v l) :
    sign k μ = sign j μ := by
  have hw : (μ.map (AntiWick.Infinite.component m)).sum = 0 := congrFun hn m
  rw [auxiliary j k μ hs]
  simp [character,hw]

theorem three_sites {l : AllMode} (hl : l ∈ circular i j k) :
    ∃ r e, l = .inr (r,e) ∧ (r = i ∨ r = j ∨ r = k) := by
  rcases l with g|⟨r,e⟩
  · simp [circular] at hl
  exact ⟨r,e,rfl,by simpa [circular,sites] using hl⟩

#print axioms sign_locked
#print axioms three_sites

end ADM.Quantum.TorusAtlas.Clip.WaveParity
