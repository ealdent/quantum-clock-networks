import GowdyVolumeRotorPotential

/-! # Nonlinear momentum transfer on the zero-q configurations

On the constant wave the momentum vanishes. Its action after the
interaction detects the exponential weight on the second field.
The unweighted q gradient cancels exactly.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open Real VolumeGraph
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 3200

variable {N m : ℕ} {c : Config N m}

def zeroQ (c : Config N m) := ∀ i, (c i).1 = 0

def contrast (δ : ℝ) := exp δ ^ 2 - exp (-δ) ^ 2

theorem contrast_pos {δ : ℝ} (hδ : 0 < δ) : 0 < contrast δ :=
  sub_pos.mpr (pow_lt_pow_left₀ (exp_strictMono (neg_lt_self hδ)) (exp_pos _).le (by decide))

theorem zeroQ.read (h : zeroQ c) (δ : ℝ) (j : ZMod N) : readQ δ j c = 0 := by
  simp [readQ,h j]

theorem zeroQ.wall_eq (h : zeroQ c) (δ η b : ℝ) (j : ZMod N) :
    wall δ η b j c = edgePsi η j c ^ 2 := by
  simp [wall,edgeQ,h.read δ]

theorem edgePsi_add (η : ℝ) (i j : ZMod N) (c : Config N m) :
    edgePsi η j (c + kick i (1,0)) = edgePsi η j c := by
  have he (a : ZMod N) : (kick (m := m) i (1,0) a).2 = 0 := by
    rw [kick_apply]
    split <;> rfl
  simp [edgePsi,readPsi,he]

theorem edgePsi_sub (η : ℝ) (i j : ZMod N) (c : Config N m) :
    edgePsi η j (c - kick i (1,0)) = edgePsi η j c := by
  have he (a : ZMod N) : (kick (m := m) i (1,0) a).2 = 0 := by
    rw [kick_apply]
    split <;> rfl
  simp [edgePsi,readPsi,he]

variable [NeZero m]

theorem signed_one (hm : 3 ≤ m) : (1 : ZMod m).valMinAbs = 1 := by
  apply (ZMod.valMinAbs_spec _ _).mpr
  refine ⟨(Int.cast_one).symm,?_⟩
  simp only [Set.mem_Ioc]
  constructor <;> omega

theorem signed_neg_one (hm : 3 ≤ m) : (-1 : ZMod m).valMinAbs = -1 := by
  apply (ZMod.valMinAbs_spec _ _).mpr
  refine ⟨by simp,?_⟩
  simp only [Set.mem_Ioc]
  constructor <;> omega

theorem zeroQ.read_add (h : zeroQ c) (hm : 3 ≤ m) (δ : ℝ) (i j : ZMod N) :
    readQ δ j (c + kick i (1,0)) = if j = i then δ else 0 := by
  simp only [readQ,Pi.add_apply,Prod.fst_add,h j,zero_add,kick_apply]
  split <;> simp [signed_one hm]

theorem zeroQ.read_sub (h : zeroQ c) (hm : 3 ≤ m) (δ : ℝ) (i j : ZMod N) :
    readQ δ j (c - kick i (1,0)) = -(if j = i then δ else 0) := by
  simp only [readQ,Pi.sub_apply,Prod.fst_sub,h j,zero_sub,kick_apply]
  split <;> simp [signed_neg_one hm]

theorem zeroQ.opposite_edges (h : zeroQ c) (hm : 3 ≤ m) (δ : ℝ) (i j : ZMod N) :
    edgeQ δ j (c - kick i (1,0)) = -edgeQ δ j (c + kick i (1,0)) := by
  simp only [edgeQ,h.read_add hm,h.read_sub hm]
  ring

theorem zeroQ.wall_difference (h : zeroQ c) (hm : 3 ≤ m) (δ η b : ℝ) (i j : ZMod N) :
    wall δ η b j (c + kick i (1,0)) - wall δ η b j (c - kick i (1,0)) =
      if j = i then contrast δ * wall δ η b j c else 0 := by
  rw [h.wall_eq,wall,wall,edgePsi_add,edgePsi_sub,h.opposite_edges hm,
    h.read_add hm,h.read_sub hm,contrast]
  split <;> ring

variable [NeZero N]

theorem zeroQ.potential_difference (h : zeroQ c) (hm : 3 ≤ m) (δ η b : ℝ) (i : ZMod N) :
    potential δ η b (c + kick i (1,0)) - potential δ η b (c - kick i (1,0)) =
      (2*π*spacing N) * (contrast δ * wall δ η b i c) := by
  rw [potential,potential,← mul_sub,← Finset.sum_sub_distrib]
  simp only [h.wall_difference hm,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem zeroQ.sum_difference (h : zeroQ c) (hm : 3 ≤ m) (δ η b : ℝ) :
    (∑ i, (potential δ η b (c + kick i (1,0)) - potential δ η b (c - kick i (1,0)))) =
      contrast δ * potential δ η b c := by
  simp_rw [h.potential_difference hm]
  rw [← Finset.mul_sum,← Finset.mul_sum,potential,mul_left_comm]

def transfer (δ hbar : ℝ) := hbar/(2*δ) * contrast δ

theorem transfer_pos {δ hbar : ℝ} (hδ : 0 < δ) (hℏ : 0 < hbar) : 0 < transfer δ hbar :=
  mul_pos (div_pos hℏ (by positivity)) (contrast_pos hδ)

theorem zeroQ.PC (h : zeroQ c) (hm : 3 ≤ m) (δ η hbar b : ℝ) :
    P (lattice N m δ η hbar) (C (lattice N m δ η hbar) b (uniform (Config N m))) c =
      -Complex.I * (transfer δ hbar : ℂ) * (potential δ η b c : ℂ) := by
  rw [P_apply]
  simp only [C_uniform,← Complex.ofReal_sub,← Complex.ofReal_sum]
  rw [h.sum_difference hm,transfer]
  push_cast
  ring

#print axioms zeroQ
#print axioms contrast
#print axioms contrast_pos
#print axioms zeroQ.read
#print axioms zeroQ.wall_eq
#print axioms edgePsi_add
#print axioms edgePsi_sub
#print axioms signed_one
#print axioms signed_neg_one
#print axioms zeroQ.read_add
#print axioms zeroQ.read_sub
#print axioms zeroQ.opposite_edges
#print axioms zeroQ.wall_difference
#print axioms zeroQ.potential_difference
#print axioms zeroQ.sum_difference
#print axioms transfer
#print axioms transfer_pos
#print axioms zeroQ.PC
end ADM.Gowdy.VolumeRotor
