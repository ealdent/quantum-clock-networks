import TorusShearPacketPoisson

/-! # Shear occupations and their coherent coefficients in every finite section -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Shear
open Filter Set
open scoped Topology BigOperators ComplexConjugate InnerProductSpace
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

def occ (g : Fin 5) (n : ℕ) : AllOcc := Multiset.replicate n (.inl g)

theorem occ_injective (g : Fin 5) : Function.Injective (occ g) := by
  intro n m he
  simpa only [occ, Multiset.card_replicate] using congrArg Multiset.card he

theorem occ_neutral (g : Fin 5) (n : ℕ) : momentum (occ g n) = 0 := by
  funext j
  simp [momentum, occ, Multiset.map_replicate, Multiset.sum_replicate, component]

def label (g : Fin 5) (z : ℂ) : Labels := Pi.single (.inl g) z

def amplitude (z : ℂ) (h : ℝ) : ℂ := (Real.sqrt h)⁻¹ • z

def mean (z : ℂ) (h : ℝ) : ℝ := ‖amplitude z h‖ ^ 2

theorem mean_eq (z : ℂ) {h : ℝ} (hh : 0 < h) :
    mean z h = h⁻¹ * ‖z‖ ^ 2 := by
  rw [mean, amplitude, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    Real.sq_sqrt hh.le]

theorem mean_pos {z : ℂ} (hz : z ≠ 0) {h : ℝ} (hh : 0 < h) : 0 < mean z h := by
  rw [mean_eq z hh]
  positivity

theorem mean_tendsto {z : ℂ} (hz : z ≠ 0) :
    Tendsto (mean z) (𝓝[>] 0) atTop := by
  refine (tendsto_inv_nhdsGT_zero.atTop_mul_const (show 0 < ‖z‖ ^ 2 by positivity)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh using (mean_eq z hh).symm

private theorem weight_repeat {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (n : ℕ) :
    Bargmann.weight (Multiset.replicate n i) = Real.sqrt (n.factorial : ℝ) := by
  rw [Bargmann.weight, Finset.prod_eq_single_of_mem i (Finset.mem_univ _),
    Multiset.count_replicate_self]
  intro j _ hj
  simp [Multiset.count_replicate, hj.symm]

/-- The other modes are in vacuum. The coefficient retains the complex phase of z. -/
theorem source_entry (S : Finset Site) (g : Fin 5) (z : ℂ) (h : ℝ) (n : ℕ) :
    source (label g z ∘ embed S) h (occ g n) =
      (Real.exp (-mean z h / 2) : ℂ) *
        (amplitude z h ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)) := by
  let i : Mode S := .inl g
  let w := center (label g z ∘ embed S) h
  have hi : w i = amplitude z h := by simp [w, center, i, label, amplitude]
  have hs : ∑ j, ‖w j‖ ^ 2 = mean z h := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), hi, mean]
    intro j _ hj
    have he : embed S j ≠ Sum.inl g := (embed S).injective.ne hj
    simp [w, center, label, Pi.single_eq_of_ne he]
  have hm : (Multiset.replicate n i).map (embed S) = occ g n := by
    rw [Multiset.map_replicate]
    rfl
  rw [source, ← hm, ← basis_left, Ray.insert_entry, coherent_apply]
  change phi (Multiset.replicate n i) w = _
  rw [phi, hs, Bargmann.coherentCoeff, Bargmann.mono, Multiset.map_replicate,
    Multiset.prod_replicate, hi, weight_repeat]

theorem source_sq (S : Finset Site) (g : Fin 5) (z : ℂ) (h : ℝ) (n : ℕ) :
    ‖source (label g z ∘ embed S) h (occ g n)‖ ^ 2 = atom (mean z h) n := by
  rw [source_entry, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← Real.exp_nat_mul, norm_div, div_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (by positivity), atom]
  rw [show ((2 : ℕ) : ℝ) * (-mean z h / 2) = -mean z h by push_cast; ring]
  rw [mean, ← pow_mul, ← pow_mul, mul_comm n]

#print axioms occ_neutral
#print axioms source_sq
end ADM.Quantum.AntiWick.Infinite.Packet.Shear
