import TorusCanonicalRow

/-! # An auxiliary one-pair implementer at a prescribed gain. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}

theorem wave_good (s c : ℝ) (A : Finset Site) (p q : ℝ) :
    Admissible (propagate s c A p q) where
  domain := propagate_regular_iff s c A p q
  charge x := by
    refine ⟨fun h => ?_,propagate_neutral s c A p q⟩
    have h₁ := propagate_neutral s c A q p h
    rwa [propagate_comp,propagate_self] at h₁

theorem wave_leaves (s c : ℝ) (A : Finset Site) (p q : ℝ)
    (hj : ∀ i ∈ A, ∀ d : Bool, j ≠ .inr (i,d)) :
    Leaves (propagate s c A p q) j :=
  ⟨fun _ hx => propagate_annihilate_outside s c A p q j hj hx,
   fun _ hx => propagate_create_outside s c A p q j hj hx⟩

theorem wave_row (s : ℝ) {c : ℝ} (hc : c ≠ 0) {A : Finset Site} (hi : i ∈ A) (t : ℝ) :
    Row (propagate s c A 0 t) i (alpha (gain s c i) t) (beta (gain s c i) t) where
  lower d _ hx := propagate_annihilate s hc hi d t hx
  raise d x hx := by
    simpa only [alpha,beta,map_div₀,map_ofNat,starRingEnd_self_apply] using
      propagate_create s hc hi d t hx

/-- A single oscillator, using an independently chosen nonzero gain. -/
def solo (i : Site) (k t : ℝ) : Motion :=
  propagate 0 (-4*siteFreq i/k) {i} 0 t

theorem solo_good (i : Site) (k t : ℝ) : Admissible (solo i k t) :=
  wave_good ..

theorem solo_leaves (i : Site) (k t : ℝ) (hj : ∀ d : Bool, j ≠ .inr (i,d)) :
    Leaves (solo i k t) j :=
  wave_leaves _ _ _ _ _ (fun u hu => by rwa [Finset.mem_singleton.mp hu])

theorem solo_row (i : Site) {k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    Row (solo i k t) i (alpha k t) (beta k t) := by
  have hi := (siteFreq_pos i).ne'
  have hc : -4*siteFreq i/k ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hi) hk
  have he : gain 0 (-4*siteFreq i/k) i = k := by
    rw [gain,neg_zero,Real.exp_zero]
    field_simp
  simpa only [he] using wave_row 0 hc (Finset.mem_singleton_self i) t
#print axioms wave_good
#print axioms wave_leaves
#print axioms wave_row
#print axioms solo_good
#print axioms solo_leaves
#print axioms solo_row

end ADM.Quantum.Osgood.Quadratic.Canonical
