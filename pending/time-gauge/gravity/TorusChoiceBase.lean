import TorusClipFlow
import TorusClipIdentity

/-! # A smooth bounded change confined to the exterior of a single shear interval -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Choice
open TorusSpace Wheeler Filter Set MeasureTheory
open LatticeCharge (Site)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral ket ket_unit vacuum vacuum_unit End)
open scoped Topology ContDiff Real InnerProductSpace ComplexConjugate ENNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)


/-- This function is zero off [2a,2a+3], including both endpoints. -/
def gate (a x : ℝ) : ℝ :=
  Real.smoothTransition (x - 2*a) * Real.smoothTransition (2*a+3-x)

theorem gate_smooth (a : ℝ) : ContDiff ℝ ∞ (gate a) :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem gate_nonneg (a x : ℝ) : 0 ≤ gate a x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem gate_le (a x : ℝ) : gate a x ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

theorem gate_zero {x : ℝ} (h : x ≤ 2*a) : gate a x = 0 := by
  rw [gate,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),zero_mul]

theorem gate_tail {x : ℝ} (h : 2*a + 3 ≤ x) : gate a x = 0 := by
  rw [gate,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),mul_zero]

theorem gate_one (a : ℝ) : gate a (2*a+1) = 1 := by
  rw [gate,Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith),one_mul]

def gain := Real.sqrt 2 * b.unit / ρ.val

theorem gain_pos : 0 < gain b ρ :=
  div_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) b.positive) ρ.property

/-- Same physical function of Q in every frame. Only its pullback to z uses the unit. -/
def bump (a : ℝ) (i : Fin 5) (z : Labels) : ℝ :=
  gate a (gain b ρ * (z (.inl i)).re)

theorem bump_raw (a : ℝ) (i : Fin 5) (z : Labels) :
    bump b ρ a i z = gate a ((rawQ b ρ b.unit z).1 i) := rfl

theorem bump_continuous (a : ℝ) (i : Fin 5) : Continuous (bump b ρ a i) :=
  (gate_smooth a).continuous.comp
    (continuous_const.mul (Complex.continuous_re.comp (continuous_apply _)))

theorem bump_bound (a : ℝ) (i : Fin 5) (z : Labels) : |bump b ρ a i z| ≤ 1 := by
  rw [bump,abs_of_nonneg (gate_nonneg _ _)]
  exact gate_le _ _

theorem bump_invariant (a : ℝ) (i : Fin 5) (j : I) :
    AntiWick.Invariant (AntiWick.Infinite.component j) (bump b ρ a i) := by
  intro τ z
  simp [bump,AntiWick.turn,AntiWick.Infinite.component,Bargmann.phase]

theorem bump_cylinder (a : ℝ) (i : Fin 5) (S : Finset Site) (z : Labels) :
    bump b ρ a i z = gate a (TorusQuantum.shearQ b ρ
      (z ∘ AntiWick.Infinite.embed S) i) := rfl

theorem bump_germ (ha : 0 < a) (i : Fin 5) (z : Labels)
    (hz : (rawQ b ρ b.unit z).1 i ≤ a) :
    bump b ρ a i =ᶠ[𝓝 z] fun _ => 0 := by
  have hc : Continuous (fun w : Labels => (rawQ b ρ b.unit w).1 i) :=
    continuous_const.mul (Complex.continuous_re.comp (continuous_apply _))
  filter_upwards [hc.continuousAt (isOpen_lt continuous_id continuous_const |>.mem_nhds
    (show (rawQ b ρ b.unit z).1 i < 2*a by linarith))] with w hw
  exact gate_zero (le_of_lt hw)

/-- Includes the full closed box on which the cutoff scheme is defined. -/
theorem agrees (ha : 0 < a) (i : Fin 5) (d : State)
    (hd : d ∈ domain s a) (f : Labels → ℝ) :
    (fun w => f w + bump b ρ a i w) =ᶠ[𝓝 (encode b ρ d.2.1 d.2.2)] f := by
  have hi := (norm_le_pi_norm d.2.1.1 i).trans (domain_iff.mp hd).2.1.1
  rw [Real.norm_eq_abs] at hi
  have hh : (rawQ b ρ b.unit (encode b ρ d.2.1 d.2.2)).1 i ≤ a := by
    rw [decodeQ]
    exact le_of_abs_le hi
  filter_upwards [bump_germ b ρ ha i _ hh] with w hw
  exact (congrArg (f w + ·) hw).trans (add_zero _)

def exterior (ha : Window u a) (i : Fin 5) (r : ℝ) (z : Labels) : ℝ :=
  symbol b ρ ha b.unit r z + bump b ρ a i z

theorem exterior_exact (ha : Window u a) (i : Fin 5) {x p : Coord}
    (hx : ‖x‖ ≤ a/4) (hp : ‖p‖ ≤ a/4) (r : ℝ) :
    exterior b ρ ha i r (encode b ρ x p) = u.H (r,x,p) := by
  have hi := (norm_le_pi_norm x.1 i).trans ((norm_fst_le _).trans hx)
  rw [Real.norm_eq_abs] at hi
  rw [exterior,exact_energy b ρ ha hx hp,bump_raw,decodeQ,
    gate_zero (show (slots x).1 i ≤ 2*a from
      (le_of_abs_le hi).trans (by linarith [ha.pos])),add_zero]

def pull (ha : Window u a) (i : Fin 5) (d : State) :=
  exterior b ρ ha i d.1 (encode b ρ d.2.1 d.2.2)

theorem all_jets (ha : Window u a) (i : Fin 5) {d : State}
    (hx : ‖d.2.1‖ < a/4) (hp : ‖d.2.2‖ < a/4) (n : ℕ) :
    iteratedFDeriv ℝ n (pull b ρ ha i) d = iteratedFDeriv ℝ n u.H d := by
  have e : pull b ρ ha i =ᶠ[𝓝 d] u.H := by
    filter_upwards [(xIn.continuous.norm.continuousAt (x:=d)).eventually (gt_mem_nhds hx),
      (pIn.continuous.norm.continuousAt (x:=d)).eventually (gt_mem_nhds hp)] with y h k
    exact exterior_exact b ρ ha i (le_of_lt h) (le_of_lt k) _
  exact (e.iteratedFDeriv ℝ n).eq_of_nhds

#print axioms gate_smooth
#print axioms bump_invariant
#print axioms bump_cylinder
#print axioms agrees
#print axioms exterior_exact
#print axioms all_jets

end ADM.Quantum.TorusAtlas.Clip.Choice
