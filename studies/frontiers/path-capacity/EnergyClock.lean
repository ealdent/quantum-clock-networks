import Frontiers.path_capacity.extensions.OrbitSpeed

/-! Finite energy clocks in an eigenbasis. With ℏ=1 and a unit
observation window, a state evolves by exp(-i H t). Repeated energies
and zero populations are allowed. -/
namespace PathClock
open Real Matrix SignalInfo SignalRead PathMoments PathCode Finset Filter Topology
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

def wave (x : ℝ) := Complex.exp (↑(-x) * Complex.I)

theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_re (x : ℝ) : (wave x).re = cos x :=
  (Complex.exp_ofReal_mul_I_re _).trans (cos_neg _)

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp only [wave,neg_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem wave_neg (x : ℝ) : wave (-x) = star (wave x) := by
  rw [wave,wave,Complex.star_def,← Complex.exp_conj]
  simp

theorem wave_difference (x y : ℝ) : star (wave x) * wave y = wave (y-x) := by
  rw [sub_eq_add_neg,wave_add,wave_neg,mul_comm]

structure Clock (d : ℕ) where
  energy : Fin d → ℝ
  p : Fin d → ℝ
  pos : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

namespace Clock
variable (C : Clock d)

def propagator (t : ℝ) := diagonal fun i => wave (C.energy i * t)

def vector (t : ℝ) (i : Fin d) := (Real.sqrt (C.p i) : ℂ) * wave (C.energy i * t)

theorem unitary (t : ℝ) : C.propagator t ∈ Frame (Fin d) := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose,propagator,diagonal_conjTranspose,diagonal_mul_diagonal]
  have h (x : ℝ) : starRingEnd ℂ (wave x) * wave x = 1 :=
    (wave_difference x x).trans (by simp [wave])
  simp [h]

theorem group (s t : ℝ) :
    C.propagator (s+t) = C.propagator s * C.propagator t := by
  simp [propagator,diagonal_mul_diagonal,mul_add,wave_add]

theorem advance (s t : ℝ) : C.vector (s+t) = C.propagator t *ᵥ C.vector s := by
  ext i
  simp [vector,propagator,mulVec_diagonal,mul_add,wave_add]
  ring

theorem units {n : ℕ} (t : Fin n → ℝ) : SignalLab.Units (C.vector ∘ t) := by
  intro j
  simp only [Function.comp_apply,vector,norm_mul,wave_norm,mul_one,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (C.pos _),C.total]

def source : Source Interval d where
  state t := ray (C.vector ∘ fun _ : Fin 1 => t.val) 0
  ps _ := posSemidef_mul_conjTranspose_self' _
  tr t := ray_trace (C.units (fun _ : Fin 1 => t.val)) 0
  regular := by
    apply continuous_matrix
    intro i j
    simp only [ray_entry,Function.comp_apply,vector,wave]
    fun_prop

theorem samples {n : ℕ} (u : Fin n → Interval) :
    C.source.sample u = pureSignals (C.units (fun i => (u i).val)) := rfl

theorem pure (x : Interval) : C.source.entropy x = 0 :=
  ray_zero (C.units (fun _ : Fin 1 => x.val)) 0

end Clock
end
end PathClock
