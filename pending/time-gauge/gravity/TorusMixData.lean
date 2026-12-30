import TorusResponse
import ScaleTTWaveValue
import LatticeCompatibility

/-! # A two-wave momentum datum and its absent TT detector

Both polarizations are admitted on each ray. The actual polarizations
are the fixed, unit-normalized cosine tensors of the 3–4–5 triangle.
-/
noncomputable section
namespace ADM.Quantum.TorusModuli.Mix
open TorusSpace Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

open ScaleTT (waveRay₁ waveRay₂ waveRay₃ waveSites waveSum rayCosine)
open EinsteinVertex (wave₁ wave₂ wave₃ k₁ k₂ k₃ A₁ A₂ A₃)
open LatticeTT (TT tensor freq)
open LatticeShear (bending)
open LatticeCharge (idx)
open LatticeLift
open Response (flow Evolution window)

variable {S T : Finset Site} {s r c : ℝ} {n : ℕ}

def source (n : ℕ) := wave₁ n + wave₂ n
def detector (n : ℕ) := wave₃ n

def pairSites (n : ℕ) (hn : 0 < n) : Finset Site :=
  ({waveRay₁ n hn,waveRay₂ n hn} : Finset TensorForm.Ray) ×ˢ Finset.univ

theorem mem_pairSites (hn : 0 < n) (i : Site) :
    i ∈ pairSites n hn ↔ i.1.val = k₁ n ∨ i.1.val = k₂ n := by
  simp [pairSites,waveRay₁,waveRay₂,← Subtype.val_inj]

theorem pairSites_card (hn : 0 < n) : (pairSites n hn).card = 4 := by
  have h : waveRay₁ n hn ≠ waveRay₂ n hn := by
    intro e
    have a := congrArg (fun p : TensorForm.Ray => p.val 0) e
    simp [waveRay₁,waveRay₂,k₁,k₂,hn.ne'] at a
  simp [pairSites,h]

theorem included (hn : 0 < n) : pairSites n hn ⊆ waveSites n hn := by
  intro i hi
  rw [mem_pairSites] at hi
  rw [ScaleTT.mem_waveSites]
  tauto

/-- Neither polarization on the detector ray is an input site. -/
def Omits (S : Finset Site) (n : ℕ) (hn : 0 < n) :=
  ∀ j : Fin 2, (waveRay₃ n hn,j) ∉ S

theorem omitted (hn : 0 < n) : Omits (pairSites n hn) n hn := by
  intro j hj
  rcases (mem_pairSites hn _).mp hj with h|h
  · have a := congrFun h 1
    simp [waveRay₃,k₃,k₁,hn.ne'] at a
  · have a := congrFun h 0
    simp [waveRay₃,k₃,k₂,hn.ne'] at a

variable (hn : 0 < n) (hs : pairSites n hn ⊆ S) (ht : waveSites n hn ⊆ T)

def sources : Coord S :=
  (0,rayCosine (waveRay₁ n hn) (fun _ => hs ((mem_pairSites hn _).mpr (.inl rfl))) A₁ +
    rayCosine (waveRay₂ n hn) (fun _ => hs ((mem_pairSites hn _).mpr (.inr rfl))) A₂)

def test : Coord T :=
  (0,rayCosine (waveRay₃ n hn) (ScaleTT.wave_mem₃ hn ht) A₃)

theorem field_sources : field (sources hn hs) = source n := by
  rw [sources,field_wave,LatticeChart.field_add,
    ScaleTT.field_rayCosine _ _ (EinsteinVertex.tt₁ n),
    ScaleTT.field_rayCosine _ _ (EinsteinVertex.tt₂ n)]
  rfl

theorem field_test : field (test hn ht) = detector n := by
  rw [test,field_wave,ScaleTT.field_rayCosine _ _ (EinsteinVertex.tt₃ n).reverse]
  exact ScaleTT.cosine_reflect _ _

include hn in
theorem detector_trace : avg (bending (detector n) (source n)) = -1 := by
  have he := ScaleTT.kinetic_waveSum hn 0 0 1 1 1 0
  simp only [waveSum,zero_smul,one_smul,zero_add,add_zero,
    zero_mul,one_mul,mul_zero] at he
  have hp := field_trig (sources hn (Finset.Subset.refl _))
  rw [field_sources] at hp
  have hm : LatticeReduced.kineticCubic (detector n) (source n) =
      avg (bending (detector n) (source n)) := by
    rw [LatticeReduced.kineticCubic,pair_add,pair_act_right (source n) (detector n) (source n),
      pair_act (source n) (source n) (detector n),sym_transpose hp.sym,
      bending,hp.trace,zero_mul,sub_zero,← two_mul,pair_comm (act (source n) (source n)) (detector n)]
  exact hm.symm.trans he

#print axioms detector_trace
#print axioms field_sources
#print axioms field_test
end ADM.Quantum.TorusModuli.Mix
