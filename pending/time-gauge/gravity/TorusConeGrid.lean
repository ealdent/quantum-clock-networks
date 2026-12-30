import TorusConePhysical

/-! # A six-dimensional grid of distinct physical triple states -/
noncomputable section
namespace ADM.Quantum.TorusCone
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open LatticeTT (freq TT tensor pol projectTT)
open TensorForm (Ray Forward forward_ne)
open ScaleTT (waveTrace waveMomentum)
open LatticeReduced (kineticCubic curvatureCubic dual stiffness)
open EinsteinVertex (vertex angular k₁ k₂ k₃ A₁ A₂ A₃ tt₁ tt₂ tt₃)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000

open TorusQuantum (Occ wave wave_card pure_wave global_sector model momentum momentum_zero Width)
open TorusForm (Block neutral_mem energy energy_ge column power power_pos mass)
variable {S : Finset Site} {c r L : ℝ} {J : ℕ}

open HJ.TensorCubic.Shell (Grid width grid_card small perturb perturb_injective)
variable {ε : ℝ} {n : ℕ}

private theorem forward_pair {n : ℕ} (hn : 0 < n) {K : ℕ} (z : Grid K) :
    Forward (perturb n (k₁ 1) z.1) ∧ Forward (perturb n (k₂ 1) z.2) ∧
    Forward (perturb n (k₁ 1) z.1 + perturb n (k₂ 1) z.2) := by
  have h : 0 < (n:ℤ) := by exact_mod_cast hn
  constructor
  · left
    simp [perturb,k₁]
    omega
  constructor
  · simp only [Forward,perturb,k₂]
    norm_num
    omega
  · left
    simp [perturb,k₁,k₂]
    omega


private theorem band_of_inv {a b X N : ℝ} (hn : 0 < N)
    (h : N⁻¹ * X ∈ Set.Ioo a b) : X ∈ Set.Ioo (N*a) (N*b) :=
  ⟨(lt_inv_mul_iff₀ hn).mp h.1,(inv_mul_lt_iff₀ hn).mp h.2⟩

def triangleOf (he : 0 < ε) (H : Cone ε) (hn : 0 < n) (g : Grid (width ε n)) :
    Triangle n := by
  have hh : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf := forward_pair hn g
  have ha := H _ _ _ (inv_pos.mpr hh) (small he hn _ g.1) (small he hn _ g.2)
  refine ⟨⟨_,hf.1⟩,⟨_,hf.2.1⟩,hf.2.2,band_of_inv hh ha.left,band_of_inv hh ha.right,
    band_of_inv hh ha.total,?_⟩
  have hv := ha.large
  rw [inv_pow,inv_mul_lt_iff₀ (sq_pos_of_pos hh)] at hv
  exact hv.trans_eq (by ring)

def gridSites (he : 0 < ε) (H : Cone ε) (hn : 0 < n) : Finset Site :=
  Finset.univ.biUnion fun g => (triangleOf he H hn g).sites

/-- There is no continuity or coherence assumption on the occupied polarization. -/
theorem select (he : 0 < ε) (H : Cone ε) (hn : 0 < n) (hs : gridSites he H hn ⊆ S)
    (hJ : 3 ≤ J) (b : ScaleTT.Frame) (ρ : Width) (hc : c ≠ 0) (hw : Matched b r S) :
    ∃ f : Grid (width ε n) → Block S J, Function.Injective f ∧ ∀ g,
      (triangleOf he H hn g).Located (f g).val ∧ growth r b.unit * n ≤ ‖column b ρ hc r (f g)‖^2 := by
  have hh : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs' (g : Grid (width ε n)) : (triangleOf he H hn g).sites ⊆ S :=
    fun _ hi => hs (Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,hi⟩)
  choose f hf hm using fun g => (triangleOf he H hn g).neutral_entry (hs' g) hh hJ b ρ hc hw
  refine ⟨f,?_,fun g => ⟨hf g,hm g⟩⟩
  intro x y e
  have hh' := hf x
  rw [e] at hh'
  obtain ⟨h₁,h₂⟩ := recover hh' (hf y)
  exact Prod.ext (perturb_injective n (k₁ 1) _ h₁) (perturb_injective n (k₂ 1) _ h₂)

#print axioms triangleOf
#print axioms select

end ADM.Quantum.TorusCone
