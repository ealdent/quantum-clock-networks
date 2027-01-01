import GowdyVolumeRotorPotential
import GowdyVolumeRotorDifference

/-! # Mixed shifts on one spatial link

Each finite displacement advances the second field at just one
site. Even across the cyclic seam, a displacement by at most half
the mesh has coordinate magnitude at least the nominal step.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History VolumeGraph Real
open scoped InnerProductSpace
set_option maxHeartbeats 1250000
set_option maxRecDepth 2800

variable {N m r : ℕ}

def bump (m r : ℕ) (i : ZMod N) : Config N m := kick i (0,r)

def jump (η : ℝ) (r : ℕ) (i : ZMod N) (c : Config N m) : ℝ :=
  η * (((c i).2 + (r : ZMod m)).valMinAbs - ((c i).2.valMinAbs : ℝ))

theorem jump_bound (hr : r ≤ m / 2) (η : ℝ) (i : ZMod N) (c : Config N m) :
    |η| * r ≤ |jump η r i c| := by
  let z := (c i).2
  have h : (r : ℤ) ≤ |(z + (r : ZMod m)).valMinAbs - z.valMinAbs| := by
    have hh := ZMod.natAbs_min_of_le_div_two m (r:ℤ)
      ((z + (r : ZMod m)).valMinAbs - z.valMinAbs) (by simp) (by simpa using hr)
    simpa only [Int.natAbs_natCast,Int.natCast_natAbs] using (Int.ofNat_le.mpr hh)
  rw [jump,abs_mul]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (abs_nonneg η)

theorem readQ_bump (δ : ℝ) (r : ℕ) (i j : ZMod N) (c : Config N m) :
    readQ δ i (c + bump m r j) = readQ δ i c := by
  simp only [readQ,bump,Pi.add_apply,Prod.fst_add,kick_apply]
  split <;> simp

theorem readPsi_bump (η : ℝ) (r : ℕ) (i : ZMod N) (c : Config N m) :
    readPsi η i (c + bump m r i) = readPsi η i c + jump η r i c := by
  simp only [readPsi,jump,bump,Pi.add_apply,Prod.snd_add,kick_apply,if_true]
  ring

theorem bump_off {i j : ZMod N} (h : i ≠ j) (r : ℕ) (c : Config N m) :
    (c + bump m r j) i = c i := by simp [bump,kick_apply,h]

theorem readPsi_off {i j : ZMod N} (h : i ≠ j) (η : ℝ) (r : ℕ) (c : Config N m) :
    readPsi η i (c + bump m r j) = readPsi η i c := by rw [readPsi,bump_off h,readPsi]

theorem one_step (hN : 3 ≤ N) (i : ZMod N) : i+1 ≠ i := by
  rw [ne_eq,add_eq_left,ZMod.one_eq_zero_iff]
  omega

theorem two_steps (hN : 3 ≤ N) (i : ZMod N) : i+1+1 ≠ i := by
  have ht : ((2:ℕ) : ZMod N) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hN
  rw [add_assoc,ne_eq,add_eq_left]
  simpa [one_add_one_eq_two] using ht

theorem wall_off {i j : ZMod N} (h : i ≠ j) (h' : i+1 ≠ j) (δ η b : ℝ)
    (r : ℕ) (c : Config N m) : wall δ η b i (c + bump m r j) = wall δ η b i c := by
  simp only [wall,edgePsi,edgeQ,readQ_bump,readPsi_off h,readPsi_off h']

theorem wall_cross (hN : 3 ≤ N) (δ η b : ℝ) (r : ℕ) (i : ZMod N) (c : Config N m) :
    wall δ η b i (c + bump m r i + bump m r (i+1)) - wall δ η b i (c + bump m r i) -
      (wall δ η b i (c + bump m r (i+1)) - wall δ η b i c) =
      -2 * (exp (readQ δ i c))^2 * (spacing N)⁻¹^2 *
        jump η r i c * jump η r (i+1) c := by
  have hi := one_step hN i
  have hj : jump η r (i+1) (c + bump m r i) = jump η r (i+1) c := by
    simp only [jump,bump_off hi]
  simp only [wall,edgePsi,edgeQ,readQ_bump,readPsi_bump,readPsi_off hi,
    readPsi_off hi.symm,hj]
  ring

theorem potential_cross [NeZero N] (hN : 3 ≤ N) (δ η b : ℝ) (r : ℕ) (i : ZMod N)
    (c : Config N m) :
    potential δ η b (c + bump m r i + bump m r (i+1)) -
      potential δ η b (c + bump m r i) -
      (potential δ η b (c + bump m r (i+1)) - potential δ η b c) =
      -2 * N * (exp (readQ δ i c))^2 * jump η r i c * jump η r (i+1) c := by
  simp only [potential,← mul_sub,← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) _]
  · rw [wall_cross hN,spacing]
    have hp := pi_pos
    have hn := NeZero.pos N
    field_simp
  · intro j _ hj
    by_cases h : j+1 = i
    · have h₁ : j ≠ i+1 := by rw [← h]; exact (two_steps hN j).symm
      have h₂ : j+1 ≠ i+1 := by simpa using hj
      rw [wall_off h₁ h₂,wall_off h₁ h₂,sub_self,sub_self,sub_self]
    · rw [add_right_comm c,wall_off hj h,wall_off hj h,sub_self]


#print axioms bump
#print axioms jump
#print axioms jump_bound
#print axioms readQ_bump
#print axioms readPsi_bump
#print axioms bump_off
#print axioms readPsi_off
#print axioms one_step
#print axioms two_steps
#print axioms wall_off
#print axioms wall_cross
#print axioms potential_cross
end ADM.Gowdy.VolumeRotor
