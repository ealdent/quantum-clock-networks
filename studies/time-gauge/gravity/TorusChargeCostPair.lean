import TorusChargeCostWitness

/-! # Balanced two-ray beams testing the sharpness of the factor two -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Cost
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

open Charge
variable {α β : Labels} {ψ : ℝ → ↥neutral}

namespace Sharp
open Escape (oneWave)
open Capped
open TorusAtlas.Clip.Boundary (particles)

abbrev target := oneWave 0
abbrev low : AllMode := .inr (axis 0,true)
def probe (i : AllMode) := tensor (vectorAt i) 1 1

def ray (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (s : Bool) : AllMode :=
  .inr ((⟨fun j => if j = 0 then (n:ℤ)*m else
    if j = 1 then (if s then (m:ℤ) else -(m:ℤ)) else 0,
    Or.inl (by change (0:ℤ) < (n:ℤ) * m; positivity)⟩,0),false)

variable {n m : ℕ} (hn : 0 < n) (hm : 0 < m)

def a := ray n m hn hm true
def b := ray n m hn hm false

theorem ab : a hn hm ≠ b hn hm := by
  intro he
  have hh := congrArg (vectorAt · 1) he
  simp [a,b,ray,vectorAt,component] at hh
  have hp : 0 < (m:ℝ) := by positivity
  linarith

def radius (n : ℕ) := Real.sqrt ((n:ℝ)^2 + 1)
def actual (n : ℕ) := 1 + radius n / n
def lateral (n : ℕ) := 1 / ((n:ℝ) * radius n)

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem ray_freq (s : Bool) : freq (ray n m hn hm s) = m * radius n := by
  rw [← size_component,size,Fin.sum_univ_three]
  have he := Real.sqrt_mul (sq_nonneg (m:ℝ)) ((n:ℝ)^2 + 1)
  rw [Real.sqrt_sq (by positivity)] at he
  unfold radius
  refine Eq.trans ?_ he
  apply congrArg Real.sqrt
  cases s <;> simp [ray,component] <;> ring

def modes : Finset AllMode := {low,a hn hm,b hn hm}

def highSq (n m : ℕ) := 1 / (2 * (n:ℝ) * m)

def center : Labels := fun i =>
  if i = low then 1 else
  if i = a hn hm ∨ i = b hn hm then (Real.sqrt (highSq n m) : ℂ) else 0

theorem support (i : AllMode) (hi : i ∉ modes hn hm) : center hn hm i = 0 := by
  simp only [modes,Finset.mem_insert,Finset.mem_singleton,not_or] at hi
  simp [center,hi]

theorem center_nonzero : center hn hm ≠ 0 := by
  intro h
  have he := congrFun h low
  simp [center] at he

theorem weighted (w : AllMode → ℝ) :
    ∑ i ∈ modes hn hm, ‖center hn hm i‖^2 * w i =
      w low + highSq n m * (w (a hn hm) + w (b hn hm)) := by
  have ha : low ≠ a hn hm := by simp [low,a,ray]
  have hb : low ≠ b hn hm := by simp [low,b,ray]
  have hu : 0 ≤ highSq n m := by unfold highSq; positivity
  simp [modes,ha,hb,ab hn hm,center,ha.symm,hb.symm,Real.sq_sqrt hu,mul_add]


theorem balance : Balanced (center hn hm) := by
  apply Escape.balanced_of_sum (support hn hm)
  intro j
  rw [weighted]
  fin_cases j <;> simp [low,axis,a,b,ray,component,highSq]
  field_simp
  ring

theorem weight_energy :
    ∑ i ∈ modes hn hm, ‖center hn hm i‖^2 * freq i = actual n := by
  rw [weighted,a,b,ray_freq,ray_freq]
  have hl : freq low = 1 := by simp [low,wave,LatticeTT.freq,LatticeTT.freqSq,axis]
  rw [hl,highSq,actual]
  field_simp
  ring

theorem low_probe : probe low = 0 := by simp [probe,tensor,low,axis,vectorAt,component]

theorem weight_lateral :
    ∑ i ∈ modes hn hm, ‖center hn hm i‖^2 * probe i = lateral n := by
  have he (s : Bool) : probe (ray n m hn hm s) =
      (m:ℝ)^2 / ((m:ℝ) * radius n) := by
    unfold probe tensor
    rw [show size (vectorAt (ray n m hn hm s)) = _ from size_component _,ray_freq]
    cases s <;> simp [vectorAt,component,ray] <;> ring
  rw [weighted,a,b,he,he,low_probe,highSq,lateral]
  have hr := radius_pos n
  field_simp
  ring


include hn in
theorem centers_limit :
    Tendsto (fun m : ℕ => center hn (Nat.succ_pos m)) atTop (𝓝 target) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N,hN⟩ := exists_nat_gt (-component 0 i)
  filter_upwards [eventually_ge_atTop N] with m hm
  have hu : (N:ℝ) < (n:ℝ)*(m+1) := by
    have hm' : (N:ℝ) ≤ m := by exact_mod_cast hm
    have hi : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact (lt_add_of_le_of_pos hm' zero_lt_one).trans_le (le_mul_of_one_le_left (by positivity) hi)
  have hi (s : Bool) : i ≠ ray n (m+1) hn (Nat.succ_pos m) s := by
    intro h
    have h' := congrArg (component 0) h
    simp [component,ray] at h'
    change component 0 i = _ at h'
    linarith
  simp only [target,oneWave,Pi.single_apply,center,a,b,hi,or_self,if_false,low]

#print axioms balance
#print axioms weight_energy
#print axioms weight_lateral
#print axioms centers_limit

end Sharp

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
