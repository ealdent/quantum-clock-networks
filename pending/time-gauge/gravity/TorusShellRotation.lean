import TorusShellNecessary

/-! # The common-translation error box is a measurable physical effect -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open TorusAtlas.Clip
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)


theorem spin_add (a t : ℝ) (v : Plane) : spin (a+t) v = spin t (spin a v) := by
  funext j
  fin_cases j <;> simp [spin,Real.cos_add,Real.sin_add] <;> ring

theorem spin_sub (a : ℝ) (u v : Plane) : spin a (u - v) = spin a u - spin a v := by
  funext j
  simp only [spin,Pi.sub_apply]
  split <;> ring

def rotated (j : I) (t : ℝ) (u : Slots) : Slots :=
  (u.1,fun i => spin ((i.1.val j:ℝ)*t) (u.2 i))

theorem rotated_close (j : I) (t : ℝ) (v : Point) (T : Set Site) (R : ℝ) (u q : Slots) :
    closeTo T R (v + t • axis j) (rotated j t u) q ↔ closeTo T R v u q := by
  have he (i : Site) : moved (v+t • axis j) i q =
      spin ((i.1.val j:ℝ)*t) (moved v i q) := by
    rw [moved,moved,LocalHessian.phase_axis,spin_add]
  simp only [closeTo,rotated,he,← spin_sub,spin_length]

theorem turnQ (j : I) (t : ℝ) (z : Labels) :
    rawQ b ρ 1 (turn (component j) t z) = rotated j t (rawQ b ρ 1 z) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun k => ?_)
  · simp [rawQ,rotated,turn,component,Bargmann.phase]
  fin_cases k <;>
    simp [-Complex.ofReal_mul,-Complex.ofReal_neg,rawQ,rotated,spin,sumLabel,diffLabel,
      turn,component,Bargmann.phase,Complex.mul_re,Complex.mul_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,mul_comm t] <;> ring

theorem turnP (j : I) (t : ℝ) (z : Labels) :
    rawP b ρ 1 (turn (component j) t z) = rotated j t (rawP b ρ 1 z) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun k => ?_)
  · simp [rawP,rotated,turn,component,Bargmann.phase]
  fin_cases k <;>
    simp [-Complex.ofReal_mul,-Complex.ofReal_neg,rawP,rotated,spin,sumLabel,diffLabel,
      turn,component,Bargmann.phase,Complex.mul_re,Complex.mul_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,mul_comm t] <;> ring

theorem orbit_turn (j : I) (t : ℝ) (z : Labels) (T : Set Site) (R : ℝ) (q p : Slots) :
    turn (component j) t z ∈ orbitTest b ρ T R q p ↔ z ∈ orbitTest b ρ T R q p := by
  simp only [orbitTest,mem_setOf_eq,turnQ,turnP]
  constructor
  · rintro ⟨v,hq,hp⟩
    refine ⟨v - t • axis j,?_,?_⟩
    · exact (rotated_close j t _ _ _ _ _).mp (by rw [sub_add_cancel]; exact hq)
    exact (rotated_close j t _ _ _ _ _).mp (by rw [sub_add_cancel]; exact hp)
  rintro ⟨v,hq,hp⟩
  exact ⟨v + t • axis j,(rotated_close j t _ _ _ _ _).mpr hq,
    (rotated_close j t _ _ _ _ _).mpr hp⟩

#print axioms orbit_turn

end ADM.Quantum.AntiWick.Infinite.Shell
