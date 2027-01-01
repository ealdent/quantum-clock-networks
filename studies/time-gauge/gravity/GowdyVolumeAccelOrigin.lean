import GowdyVolumeAccelStatic

/-! # A physical packet supported where q vanishes

The packet fixes the first field to zero at every site and is
constant in the second field. A single positive q displacement
couples it to the next field configuration by the total momentum.
-/
noncomputable section
namespace ADM.Gowdy.VolumeAccel
open History VolumeProp VolumeGraph VolumeRotor Filter Real
open scoped Topology InnerProductSpace Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200

def origin (N m : ℕ) : Space N m := WithLp.toLp 2 fun c => if zeroQ c then 1 else 0

variable {N m : ℕ}

theorem origin_apply (c : Config N m) : origin N m c = if zeroQ c then 1 else 0 := rfl

theorem origin_one {c : Config N m} (hc : zeroQ c) : origin N m c = 1 := if_pos hc

theorem origin_zero {c : Config N m} (hc : ¬ zeroQ c) : origin N m c = 0 := if_neg hc

theorem rotated (c : Config N m) : zeroQ (rotate 1 c) ↔ zeroQ c := by
  constructor
  · intro h i
    have hi := h (i-1)
    rwa [rotate_apply,sub_add_cancel] at hi
  exact fun h i => h (i+1)

theorem origin_psi (c : Config N m) (i : ZMod N) :
    origin N m (c + kick i (0,1)) = origin N m (c - kick i (0,1)) := by
  have hu (j : ZMod N) : (kick (m := m) i (0,1) j).1 = 0 := by
    rw [kick_apply]
    split <;> rfl
  simp [origin_apply,zeroQ,hu]

def nextQ (i : ZMod N) (c : Config N m) := c + kick i (1,0)

variable [NeZero m]

theorem nextQ_no {c : Config N m} (hc : zeroQ c) (hm : 3 ≤ m) (i : ZMod N) :
    ¬ zeroQ (nextQ i c) ∧ ¬ zeroQ (c - kick i (1,0)) := by
  constructor
  · intro h
    have he := h.read 1 i
    rw [nextQ,hc.read_add hm,if_pos rfl] at he
    exact one_ne_zero he
  · intro h
    have he := h.read 1 i
    rw [hc.read_sub hm,if_pos rfl] at he
    exact neg_ne_zero.mpr one_ne_zero he

omit [NeZero m] in
theorem nextQ_off {c : Config N m} (hc : zeroQ c) (hm : 3 ≤ m) {i j : ZMod N}
    (hji : j ≠ i) :
    ¬ zeroQ (nextQ i c + kick j (1,0)) ∧ ¬ zeroQ (nextQ i c - kick j (1,0)) := by
  have hu : (kick (m := m) j (1,0) i).1 = 0 := by rw [kick_apply,if_neg hji.symm]; rfl
  have hn : (nextQ i c i).1 ≠ 0 := by
    have h : (1 : ZMod m) ≠ 0 := by rw [Ne,ZMod.one_eq_zero_iff]; omega
    simpa [nextQ,kick_apply,hc i] using h
  constructor
  · intro h
    exact hn (by simpa only [Pi.add_apply,Prod.fst_add,hu,add_zero] using h i)
  · intro h
    exact hn (by simpa only [Pi.sub_apply,Prod.fst_sub,hu,sub_zero] using h i)

omit [NeZero m] in
theorem twice_no {c : Config N m} (hc : zeroQ c) (hm : 3 ≤ m) (i : ZMod N) :
    ¬ zeroQ (nextQ i c + kick i (1,0)) := by
  intro h
  have hh := h i
  have hn : ((2 : ℕ) : ZMod m) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hm
  exact hn (by simpa [nextQ,kick_apply,hc i,one_add_one_eq_two] using hh)

variable [NeZero N] (δ η hbar : ℝ)
local notation "A" => lattice N m δ η hbar

theorem origin_fixed : origin N m ∈ fixed A := by
  rw [mem_fixed]
  change turn N m (origin N m) = origin N m
  ext c
  rw [turn_apply,origin_apply,origin_apply,rotated]

def fixedOrigin (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) : fixed (lattice N m δ η hbar) :=
  ⟨origin _ _,origin_fixed δ η hbar⟩

theorem M_origin (i : ZMod N) : (A).M i (origin N m) = 0 := by
  ext c
  rw [M_apply,origin_psi,sub_self,mul_zero,PiLp.zero_apply]

theorem P_vanish {c : Config N m} (hc : zeroQ c) (hm : 3 ≤ m) {x : Space N m}
    (h : ∀ d, ¬ zeroQ d → x d = 0) : P A x c = 0 := by
  rw [P_apply]
  have ht (i : ZMod N) : x (c + kick i (1,0)) - x (c - kick i (1,0)) = 0 := by
    change x (nextQ i c) - x (c - kick i (1,0)) = 0
    rw [h _ (nextQ_no hc hm i).1,h _ (nextQ_no hc hm i).2,sub_self]
  simp only [ht,Finset.sum_const_zero,mul_zero]

theorem P_next {c : Config N m} (hc : zeroQ c) (hm : 3 ≤ m) (i : ZMod N)
    {x : Space N m} (h : ∀ d, ¬ zeroQ d → x d = 0) :
    P A x (nextQ i c) = Complex.I * ((hbar/(2*δ):ℝ):ℂ) * x c := by
  rw [P_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ i) _]
  · rw [h _ (twice_no hc hm i),nextQ,add_sub_cancel_right,zero_sub]
    ring
  · intro j _ hj
    rw [h _ (nextQ_off hc hm hj).1,h _ (nextQ_off hc hm hj).2,sub_self]

#print axioms origin
#print axioms origin_apply
#print axioms origin_one
#print axioms origin_zero
#print axioms rotated
#print axioms origin_psi
#print axioms nextQ
#print axioms nextQ_no
#print axioms nextQ_off
#print axioms twice_no
#print axioms origin_fixed
#print axioms fixedOrigin
#print axioms M_origin
#print axioms P_vanish
#print axioms P_next
end ADM.Gowdy.VolumeAccel
