import ScaleTTBase
import LatticeShearMode
import EinsteinVertexPolarization
import LatticeTTSpan

/-! # The six sites and the real cosine data for a scaled 3–4–5 triangle -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace LatticeChart
open LatticeCharge (Site)
open LatticeTT (TT tensor pol freq frequency_neg)
open TensorForm (Ray forward_ne)
open EinsteinVertex
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

def waveRay₁ (n : ℕ) (hn : 0 < n) : Ray := ⟨k₁ n, by left; simp [k₁,hn]⟩
def waveRay₂ (n : ℕ) (hn : 0 < n) : Ray := ⟨k₂ n, by right; left; simp [k₂,hn]⟩
def waveRay₃ (n : ℕ) (hn : 0 < n) : Ray := ⟨-k₃ n, by left; simp [k₃,hn]⟩

/-- Include both polarizations, independently of the catalog's choice of basis. -/
def waveSites (n : ℕ) (hn : 0 < n) : Finset Site :=
  ({waveRay₁ n hn, waveRay₂ n hn, waveRay₃ n hn} : Finset Ray) ×ˢ Finset.univ

variable {n m : ℕ} {S : Finset Site}

theorem mem_waveSites (hn : 0 < n) (i : Site) :
    i ∈ waveSites n hn ↔ i.1.val = k₁ n ∨ i.1.val = k₂ n ∨ i.1.val = -k₃ n := by
  simp [waveSites, waveRay₁, waveRay₂, waveRay₃, ← Subtype.val_inj]

theorem waveSites_card (hn : 0 < n) : (waveSites n hn).card = 6 := by
  have a : waveRay₁ n hn ≠ waveRay₂ n hn := by
    intro h
    have u := congrArg (fun x : Ray => x.val 0) h
    simp [waveRay₁,waveRay₂,k₁,k₂,hn.ne'] at u
  have b : waveRay₁ n hn ≠ waveRay₃ n hn := by
    intro h
    have u := congrArg (fun x : Ray => x.val 1) h
    simp [waveRay₁,waveRay₃,k₁,k₃,hn.ne'] at u
  have c : waveRay₂ n hn ≠ waveRay₃ n hn := by
    intro h
    have u := congrArg (fun x : Ray => x.val 0) h
    simp [waveRay₂,waveRay₃,k₂,k₃,hn.ne'] at u
  simp [waveSites,a,b,c]

theorem waveSites_disjoint (hn : 0 < n) (hm : 0 < m) (hne : n ≠ m) :
    Disjoint (waveSites n hn) (waveSites m hm) := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  rcases (mem_waveSites hn i).mp hi with h|h|h <;>
    rcases (mem_waveSites hm i).mp hj with k|k|k <;>
    have a := congrFun (h.symm.trans k) 0 <;>
    have b := congrFun (h.symm.trans k) 1 <;>
    simp [k₁,k₂,k₃] at a b <;> omega

theorem waveSites_freq (hn : 0 < n) {i : Site} (hi : i ∈ waveSites n hn) :
    3 * (n:ℝ) ≤ freq i.1.val ∧ freq i.1.val ≤ 5 * (n:ℝ) := by
  rcases (mem_waveSites hn i).mp hi with h|h|h <;>
    simp only [h,frequency_neg,freq₁,freq₂,freq₃] <;> constructor <;> linarith

/-- Both the metric and its frequency-weighted momentum have this form. -/
def waveSum (n : ℕ) (x y z : ℝ) :=
  x • wave₁ n + y • wave₂ n + z • wave₃ n

/-- A single TT polarization tensor in the catalog's two cosine coordinates. -/
def rayCosine (p : Ray) (hp : ∀ j : Fin 2, (p,j) ∈ S) (A : Tensor ℝ) : Coord S :=
  (pair (pol p.val 0) A / 2) • unitCoord ⟨(p,0),hp 0⟩ 1 +
  (pair (pol p.val 1) A / 2) • unitCoord ⟨(p,1),hp 1⟩ 1

theorem field_rayCosine (p : Ray) (hp : ∀ j : Fin 2, (p,j) ∈ S) {A : Tensor ℝ}
    (hA : TT p.val A) :
    field (rayCosine p hp A) = tensor p.val A (Real.pi/2) := by
  rw [rayCosine,field_add,field_scale,field_scale,LatticeShear.unit_wave,LatticeShear.unit_wave]
  exact (wave_expand (forward_ne p.property) hA _).symm

theorem cosine_reflect (p : LatticeTT.Lattice) (A : Tensor ℝ) :
    tensor (-p) A (Real.pi/2) = tensor p A (Real.pi/2) := by
  have e : LocalHessian.sine (-p) (Real.pi/2) = LocalHessian.sine p (Real.pi/2) := by
    apply eval_ext
    intro x
    have he : LocalHessian.phase (-p) x = -LocalHessian.phase p x := by simp [LocalHessian.phase]
    rw [LocalHessian.sine_eval,LocalHessian.sine_eval,he,
      Real.sin_add_pi_div_two,Real.sin_add_pi_div_two,Real.cos_neg]
  unfold tensor
  rw [e]

variable (hn : 0 < n) (hS : waveSites n hn ⊆ S)

include hS in
theorem wave_mem₁ (i : Fin 2) : (waveRay₁ n hn,i) ∈ S :=
  hS ((mem_waveSites hn _).mpr (.inl rfl))

include hS in
theorem wave_mem₂ (i : Fin 2) : (waveRay₂ n hn,i) ∈ S :=
  hS ((mem_waveSites hn _).mpr (.inr (.inl rfl)))

include hS in
theorem wave_mem₃ (i : Fin 2) : (waveRay₃ n hn,i) ∈ S :=
  hS ((mem_waveSites hn _).mpr (.inr (.inr rfl)))

/-- Coordinates are zero on any extra sites in the regulator. -/
def waveCoord (x y z : ℝ) : Coord S :=
  x • rayCosine (waveRay₁ n hn) (wave_mem₁ hn hS) A₁ +
  y • rayCosine (waveRay₂ n hn) (wave_mem₂ hn hS) A₂ +
  z • rayCosine (waveRay₃ n hn) (wave_mem₃ hn hS) A₃

theorem field_waveCoord (x y z : ℝ) :
    field (waveCoord hn hS x y z) = waveSum n x y z := by
  simp only [waveCoord,field_add,field_scale]
  rw [field_rayCosine _ _ (tt₁ n),field_rayCosine _ _ (tt₂ n),
    field_rayCosine _ _ (tt₃ n).reverse]
  simp only [waveRay₁,waveRay₂,waveRay₃,cosine_reflect,waveSum,wave₁,wave₂,wave₃]

def waveMomentum (b : Frame) : Coord S →ₗ[ℝ] Coord S where
  toFun x i j := b.width i.val ^ 2 * x i j
  map_add' x y := by funext i j; exact mul_add _ _ _
  map_smul' a x := by
    funext i j
    exact mul_left_comm _ a _

theorem waveMomentum_unit (b : Frame) (i : ↥S) (j : Fin 2) :
    waveMomentum b (unitCoord i j) = b.width i.val ^ 2 • unitCoord i j := by
  classical
  funext k l
  change b.width k.val ^ 2 * unitCoord i j k l = b.width i.val ^ 2 * unitCoord i j k l
  by_cases e : k = i
  · rw [e]
  simp [unitCoord,e]

theorem waveMomentum_cosine (b : Frame) (p : Ray) (hp : ∀ i : Fin 2, (p,i) ∈ S)
    (A : Tensor ℝ) (v : ℝ) (hv : ∀ i : Fin 2, b.width (p,i)^2 = v) :
    waveMomentum b (rayCosine p hp A) = v • rayCosine p hp A := by
  simp only [rayCosine,map_add,map_smul,waveMomentum_unit,hv,smul_add]
  rw [smul_comm _ v,smul_comm _ v]

/-- The inverse metric factor in the dual exactly cancels the log-scale factor
in the squared widths. Only the six indicated widths are needed. -/
theorem wave_dual (b : Frame) (r : ℝ)
    (h : ∀ i ∈ waveSites n hn, b.width i ^ 2 = Real.exp (2*r) * freq i.1.val / 2)
    (x y z : ℝ) :
    LatticeReduced.dual r (field (waveMomentum b (waveCoord hn hS x y z))) =
      waveSum n (x * (3 * (n:ℝ) / 2)) (y * (4 * (n:ℝ) / 2)) (z * (5 * (n:ℝ) / 2)) := by
  have e₁ (i : Fin 2) : b.width (waveRay₁ n hn,i)^2 = Real.exp (2*r) * (3 * (n:ℝ)) / 2 := by
    rw [h _ (wave_mem₁ hn (Finset.Subset.refl _) i)]
    exact congrArg (fun u => Real.exp (2*r) * u / 2) (freq₁ n)
  have e₂ (i : Fin 2) : b.width (waveRay₂ n hn,i)^2 = Real.exp (2*r) * (4 * (n:ℝ)) / 2 := by
    rw [h _ (wave_mem₂ hn (Finset.Subset.refl _) i)]
    exact congrArg (fun u => Real.exp (2*r) * u / 2) (freq₂ n)
  have e₃ (i : Fin 2) : b.width (waveRay₃ n hn,i)^2 = Real.exp (2*r) * (5 * (n:ℝ)) / 2 := by
    rw [h _ (wave_mem₃ hn (Finset.Subset.refl _) i)]
    simp only [waveRay₃,frequency_neg,freq₃]
  have cancel (a t : ℝ) : Real.exp (-(2*r)) * (a * (Real.exp (2*r) * t / 2)) =
      a * (t / 2) := by rw [Real.exp_neg]; field_simp
  rw [LatticeReduced.dual,← field_scale,← field_waveCoord hn hS]
  simp only [waveCoord,map_add,map_smul,waveMomentum_cosine b _ _ _ _ e₁,
    waveMomentum_cosine b _ _ _ _ e₂,waveMomentum_cosine b _ _ _ _ e₃,smul_add,smul_smul,cancel]

#print axioms waveSites_card
#print axioms waveSites_disjoint
#print axioms field_rayCosine
#print axioms field_waveCoord
#print axioms wave_dual

end ADM.Quantum.ScaleTT
