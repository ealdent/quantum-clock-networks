import GowdyBackTrig

/-! # An arbitrary finite set of real circle modes, including the zero mode -/
noncomputable section
namespace ADM.Gowdy.Back
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff
set_option maxHeartbeats 1000000

structure Frame (ι : Type*) where
  freq : ι → ℕ
  phase : ι → ℝ
  scale : ι → ℝ
  partner : ι ≃ ι
  weight : ι → ℝ
  flip : ∀ i, partner (partner i) = i
  same : ∀ i, freq (partner i) = freq i
  skew : ∀ i, weight (partner i) = -weight i
  gradient : ∀ i x, -(freq i : ℝ)*scale i*Real.sin ((freq i:ℝ)*x+phase i) =
    weight i * harmonic (freq (partner i)) (phase (partner i)) (scale (partner i)) x
  unit : ∀ i, (∫ x in (0:ℝ)..period, harmonic (freq i) (phase i) (scale i) x *
    harmonic (freq i) (phase i) (scale i) x) = 1
  orth : ∀ i j, i ≠ j → (∫ x in (0:ℝ)..period,
    harmonic (freq i) (phase i) (scale i) x * harmonic (freq j) (phase j) (scale j) x) = 0

/-- None labels the homogeneous amplitude. False means cosine, true sine. -/
abbrev Index (α : Type*) := Option (α × Bool)

structure Cutoff (α : Type*) where
  k : α → ℕ
  inj : Function.Injective k
  pos : ∀ i, 0 < k i

namespace Cutoff
variable {α : Type*} (K : Cutoff α)

def freq : Index α → ℕ
  | none => 0
  | some (i,_) => K.k i

def phase : Index α → ℝ
  | some (_,true) => -(Real.pi/2)
  | _ => 0

def scale : Index α → ℝ
  | none => (Real.sqrt period)⁻¹
  | some _ => (Real.sqrt Real.pi)⁻¹

def swap : Index α → Index α
  | none => none
  | some (i,b) => some (i,!b)

theorem swap_swap (i : Index α) : swap (swap i) = i := by
  rcases i with _|⟨i,b⟩ <;> simp [swap]

def partner : Index α ≃ Index α where
  toFun := swap
  invFun := swap
  left_inv := swap_swap
  right_inv := swap_swap

def weight : Index α → ℝ
  | none => 0
  | some (i,false) => -(K.k i : ℝ)
  | some (i,true) => K.k i

theorem gradient (i : Index α) (x : ℝ) :
    -(K.freq i : ℝ)*scale i*Real.sin ((K.freq i:ℝ)*x+phase i) =
    K.weight i * harmonic (K.freq (swap i)) (phase (swap i)) (scale (swap i)) x := by
  rcases i with _|⟨i,b⟩
  · simp [freq,weight]
  cases b <;> simp [freq,weight,phase,swap,scale,harmonic,← sub_eq_add_neg,
    Real.cos_sub_pi_div_two,Real.sin_sub_pi_div_two] <;> ring

theorem unit (i : Index α) :
    (∫ x in (0:ℝ)..period, harmonic (K.freq i) (phase i) (scale i) x *
      harmonic (K.freq i) (phase i) (scale i) x) = 1 := by
  rcases i with _|⟨i,b⟩
  · exact harmonic_constant
  · simp only [freq,scale,harmonic_same (K.pos i),sub_self,Real.cos_zero]

theorem orth (i j : Index α) (hne : i ≠ j) :
    (∫ x in (0:ℝ)..period, harmonic (K.freq i) (phase i) (scale i) x *
      harmonic (K.freq j) (phase j) (scale j) x) = 0 := by
  by_cases e : K.freq i = K.freq j
  · rcases i with _|⟨i,b⟩ <;> rcases j with _|⟨j,c⟩
    · exact (hne rfl).elim
    · exact ((K.pos j).ne e).elim
    · exact ((K.pos i).ne' e).elim
    · have hij : i = j := K.inj e
      subst j
      cases b <;> cases c <;> first
        | exact (hne rfl).elim
        | simp [freq,scale,phase,harmonic_same (K.pos i),Real.cos_pi_div_two]
  · exact harmonic_orthogonal e _ _ _ _

def frame : Frame (Index α) where
  freq := K.freq
  phase := phase
  scale := scale
  partner := partner
  weight := K.weight
  flip := swap_swap
  same := by rintro (_|⟨i,b⟩) <;> rfl
  skew := by
    rintro (_|⟨i,b⟩)
    · simp [partner,swap,weight]
    · cases b <;> simp [partner,swap,weight]
  gradient := K.gradient
  unit := K.unit
  orth := K.orth

def first (n : ℕ) : Cutoff (Fin n) where
  k i := i.val + 1
  inj := fun _ _ e => Fin.ext (Nat.succ.inj e)
  pos _ := Nat.succ_pos _

#print axioms frame
#print axioms first
end Cutoff
end ADM.Gowdy.Back
