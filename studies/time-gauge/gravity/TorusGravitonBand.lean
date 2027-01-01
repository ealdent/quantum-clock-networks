import TorusGravitonPrecision

/-! # One sequence of finite-band instruments, fixed before the evolution -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
open Fluct (Family)
open AntiWick.Infinite (Space)
variable {k T : ℝ} {i : Site} {R : Family}

open AntiWick.Infinite (End)
open Sample (ev ev_eq ev_real Hilbert)
variable {N : ℕ} {x : Hilbert} {y ε : ℝ}

def axial (n : ℕ) : Site :=
  (⟨fun j => if j = 0 then ((n:ℤ)+1) else 0,Or.inl (by dsimp; omega)⟩,0)

theorem freq_axial (n : ℕ) : siteFreq (axial n) = (n:ℝ) + 1 := by
  change LatticeTT.freq (axial n).1.val = _
  simp [LatticeTT.freq,LatticeTT.freqSq,axial,Real.sqrt_sq (show (0:ℝ) ≤ n+1 by positivity)]

def band (n : ℕ) : Finset Site :=
  (Finset.range (n+1)).image (fun j => axial (n+j))

theorem band_card (n : ℕ) : (band n).card = n+1 := by
  unfold band
  rw [Finset.card_image_of_injective,Finset.card_range]
  intro j l he
  have e := congrArg (fun i : Site => i.1.val 0) he
  simp [axial] at e
  exact e

theorem band_ne (n : ℕ) : (band n).Nonempty :=
  Finset.card_pos.mp (by rw [band_card]; omega)

theorem band_freq {n : ℕ} (hi : i ∈ band n) : (n:ℝ) ≤ siteFreq i ∧
    siteFreq i ≤ 2*n+1 ∧ i.1.val 1 = 0 := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  have h : (j:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [freq_axial,Nat.cast_add]
  exact ⟨by linarith [Nat.cast_nonneg (α:=ℝ) j],by linarith,by simp [axial]⟩

def reader (n : ℕ) : End :=
  quadrature (collective (band n) (fun i => down i n))

theorem reader_sa (n : ℕ) : IsSelfAdjoint (reader n) := quadrature_sa _

theorem reader_norm (n : ℕ) : ‖reader n‖ ≤ 1 :=
  quadrature_norm (collective_norm _ _ fun i _ => down_norm i n)

#print axioms freq_axial
#print axioms band_card
#print axioms band_ne
#print axioms band_freq
#print axioms reader_sa
#print axioms reader_norm

end ADM.Quantum.Osgood.Pair
