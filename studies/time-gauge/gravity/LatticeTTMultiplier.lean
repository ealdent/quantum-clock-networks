import LatticeTTSpan

/-! Radial multipliers on finite sums of smooth TT modes, independent
of the representation as a sum. No restriction on the multiplier at 0
is used since the constant metric directions have been excluded. -/
noncomputable section
namespace ADM.Quantum.LatticeTT
open TorusSpace Wheeler
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value
variable {p : Lattice} {A : Tensor ℝ}

def Radial (a : ℝ → ℝ) (x y : modeSpace) : Prop := ∀ ⦃p A⦄, p ≠ 0 → TT p A → ∀ r,
  pairing (mode p A r) y.val = a (freq p) * pairing (mode p A r) x.val

variable {a b : ℝ → ℝ} {x y u v : modeSpace}

theorem Radial.add (h : Radial a x y) (k : Radial a u v) : Radial a (x+u) (y+v) := by
  intro p A hp ha r
  simp only [Submodule.coe_add,map_add,h hp ha,k hp ha,mul_add]

theorem Radial.scale (h : Radial a x y) (t : ℝ) : Radial a (t • x) (t • y) := by
  intro p A hp ha r
  simp only [Submodule.coe_smul_of_tower,map_smul,smul_eq_mul,h hp ha]
  ring

theorem Radial.unique (h : Radial a x y) (k : Radial a x v) : y = v :=
  mode_ext (fun hp ha r => (h hp ha r).trans (k hp ha r).symm)

theorem radial_standing (a : ℝ → ℝ) (hp : p ≠ 0) (ha : TT p A) (r : ℝ) :
    Radial a (standing hp ha r) (a (freq p) • standing hp ha r) := by
  intro q B _ _ s
  rw [Submodule.coe_smul_of_tower,map_smul,smul_eq_mul,standing_val]
  by_cases he : q = p
  · rw [he]
  by_cases hn : q = -p
  · rw [hn,frequency_neg]
  rw [pairing_other he hn,mul_zero,mul_zero]

theorem radial_exists (a : ℝ → ℝ) (x : modeSpace) : ∃ y, Radial a x y := by
  induction x using mode_induction with
  | step hp ha r => exact ⟨_,radial_standing a hp ha r⟩
  | zero =>
    refine ⟨0,?_⟩
    intro p A _ _ r
    simp
  | add x y h k => exact ⟨_,h.choose_spec.add k.choose_spec⟩
  | smul t x h => exact ⟨_,h.choose_spec.scale t⟩

def spectral (a : ℝ → ℝ) : Module.End ℝ modeSpace where
  toFun x := (radial_exists a x).choose
  map_add' x y := (radial_exists a _).choose_spec.unique
    ((radial_exists a x).choose_spec.add (radial_exists a y).choose_spec)
  map_smul' t x := (radial_exists a _).choose_spec.unique
    ((radial_exists a x).choose_spec.scale t)

theorem radial_spectral (a : ℝ → ℝ) (x : modeSpace) : Radial a x (spectral a x) :=
  (radial_exists a x).choose_spec

theorem spectral_mode (a : ℝ → ℝ) (hp : p ≠ 0) (ha : TT p A) (r : ℝ) :
    spectral a (standing hp ha r) = a (freq p) • standing hp ha r :=
  (radial_spectral a _).unique (radial_standing a hp ha r)

theorem spectral_comp (a b c : ℝ → ℝ) (h : ∀ t, 0 < t → a t * b t = c t)
    (x : modeSpace) : spectral a (spectral b x) = spectral c x := by
  apply mode_ext
  intro p A hp ha r
  rw [radial_spectral a _ hp ha,radial_spectral b _ hp ha,radial_spectral c _ hp ha,
    ← mul_assoc,h _ (freq_pos hp)]

theorem spectral_symmetric (a : ℝ → ℝ) (x y : modeSpace) :
    pairing (spectral a x).val y.val = pairing x.val (spectral a y).val := by
  induction x using mode_induction with
  | step hp ha r =>
    rw [spectral_mode,Submodule.coe_smul_of_tower,map_smul,LinearMap.smul_apply,
      smul_eq_mul,standing_val,radial_spectral a _ hp ha]
  | zero => simp
  | add x y h k => simp only [map_add,Submodule.coe_add,LinearMap.add_apply,h,k]
  | smul t x h => simp only [map_smul,Submodule.coe_smul_of_tower,LinearMap.smul_apply,h]

theorem spectral_injective (a : ℝ → ℝ) (h : ∀ t, 0 < t → a t ≠ 0) :
    Function.Injective (spectral a) := by
  intro x y e
  apply mode_ext
  intro p A hp ha r
  apply mul_left_cancel₀ (h _ (freq_pos hp))
  rw [← radial_spectral a x hp ha,← radial_spectral a y hp ha,e]

theorem spectral_positive (a : ℝ → ℝ) (h : ∀ t, 0 < t → 0 < a t)
    (hx : x ≠ 0) : 0 < pairing (spectral a x).val x.val := by
  let b := fun t => Real.sqrt (a t)
  have hb : ∀ t, 0 < t → b t ≠ 0 := fun t ht => (Real.sqrt_pos.mpr (h t ht)).ne'
  have e : spectral b x ≠ 0 := fun e => hx (spectral_injective b hb (e.trans (map_zero _).symm))
  have hc : ∀ t, 0 < t → b t * b t = a t :=
    fun t ht => Real.mul_self_sqrt (h t ht).le
  rw [← spectral_comp b b a hc,spectral_symmetric]
  exact mode_positive e

#print axioms spectral_mode
#print axioms spectral_symmetric
#print axioms spectral_positive
end ADM.Quantum.LatticeTT
