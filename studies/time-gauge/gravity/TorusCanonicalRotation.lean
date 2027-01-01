import TorusCanonicalRotationBase

/-! The full number-domain rotation and its finite-site restriction. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open Pair (gain waveAngle)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

variable {i : Site} {j : AllMode} {μ : AllOcc} {x : Space} {θ φ : Site → ℝ}
  {s c t : ℝ} {A : Finset Site}

theorem rotate_lower (θ : Site → ℝ) (j : AllMode) (hx : regular x) :
    fullAnnihilate j (rotate θ x) = rotate θ (rotor (slotAngle θ j) • fullAnnihilate j x) := by
  obtain ⟨_,hy⟩ := ((rotate_admissible θ).domain x).mpr hx
  obtain ⟨_,hx⟩ := hx
  refine lp.ext (funext fun μ => ?_)
  rw [fullAnnihilate_apply _ hy,rotate_apply,rotate_apply,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,fullAnnihilate_apply _ hx,energy_cons,rotor_add]
  ring

theorem rotate_raise (θ : Site → ℝ) (j : AllMode) (hx : regular x) :
    fullCreate j (rotate θ x) = rotate θ (conj (rotor (slotAngle θ j)) • fullCreate j x) := by
  obtain ⟨_,hy⟩ := ((rotate_admissible θ).domain x).mpr hx
  obtain ⟨_,hx⟩ := hx
  refine lp.ext (funext fun μ => ?_)
  rw [rotate_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hj : j ∈ μ
  · obtain ⟨ν,rfl⟩ := Multiset.exists_cons_of_mem hj
    rw [fullCreate_cons _ hy,fullCreate_cons _ hx,rotate_apply,rotor_conj,
      ← mul_assoc (rotor _),← rotor_add,energy_cons,add_comm (slotAngle θ j),add_neg_cancel_right]
    ring
  rw [fullCreate_absent _ hy hj,fullCreate_absent _ hx hj,mul_zero,mul_zero]

theorem rotate_row (θ : Site → ℝ) (i : Site) :
    Row (rotate θ) i (Complex.exp (-Complex.I * (θ i:ℂ))) 0 where
  lower d x hx := by simpa only [zero_smul,add_zero] using rotate_lower θ (.inr (i,d)) hx
  raise d x hx := by simpa only [map_zero,zero_smul,add_zero] using rotate_raise θ (.inr (i,d)) hx

theorem rotate_leaves (hj : slotAngle θ j = 0) : Leaves (rotate θ) j where
  lower _ hx := by rw [rotate_lower θ j hx,hj,rotor_zero,one_smul]
  raise _ hx := by rw [rotate_raise θ j hx,hj,rotor_zero,map_one,one_smul]

theorem rotate_shear (θ : Site → ℝ) (j : Fin 5) :
    Leaves (rotate θ) (.inl j) := rotate_leaves rfl

theorem rotate_zero (h : θ i = 0) (d : Bool) :
    Leaves (rotate θ) (.inr (i,d)) := rotate_leaves h

def only (A : Finset Site) (θ : Site → ℝ) (i : Site) : ℝ := if i ∈ A then θ i else 0

def wave (s c t : ℝ) (i : Site) : ℝ := waveAngle (gain s c i) t

def elapsed (s c t : ℝ) : ℝ := (-4/c) * Real.exp (-s) * (1 - Real.exp (-t))

theorem wave_eq (s c t : ℝ) (i : Site) :
    wave s c t i = siteFreq i * elapsed s c t := by
  unfold wave waveAngle gain elapsed
  ring

theorem only_energy (θ : Site → ℝ) (hμ : Inside A μ) :
    energy (only A θ) μ = energy θ μ := by
  unfold energy
  congr 1
  refine Multiset.map_congr rfl ?_
  intro j hj
  obtain ⟨i,hi,d,rfl⟩ := hμ j hj
  exact if_pos hi

theorem only_basis (θ : Site → ℝ) (hμ : Inside A μ) :
    rotate (only A θ) (basis AllMode μ) = rotate θ (basis AllMode μ) := by
  rw [rotate_basis,rotate_basis,only_energy θ hμ]

theorem only_apply (θ : Site → ℝ) (hx : ∀ μ, x μ ≠ 0 → Inside A μ) :
    rotate (only A θ) x = rotate θ x := by
  refine lp.ext (funext fun μ => ?_)
  rw [rotate_apply,rotate_apply]
  by_cases hμ : x μ = 0
  · rw [hμ,mul_zero,mul_zero]
  rw [only_energy θ (hx μ hμ)]

#print axioms rotate_row
#print axioms rotate_shear
#print axioms rotate_zero
#print axioms wave_eq
#print axioms only_basis
#print axioms only_apply
end ADM.Quantum.Osgood.Quadratic.Canonical
