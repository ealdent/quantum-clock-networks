import NormalSparse
import NormalSymbol

/-! # One ordinary lapse and a pure metric obstruction on an invariant domain -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

/-- Pure metric probes. No scalar configuration operator occurs. -/
def surfaceEnergy := gradientTest halfDensity

theorem half_pointwise (n : ℕ) (z : Q) :
    |region.calculus.value z (smearedHalf (mode n))| ≤ region.calculus.value z halfDensity := by
  let y := region.read z halfDensity
  have pos (x : Point) : 0 < eval x y := by
    rw [show y = region.read z halfDensity from rfl,read_halfDensity]
    exact Real.sqrt_pos.mpr (g_positive z x)
  have nonneg (a : R) (ha : ∀ x, 0 ≤ eval x a) : 0 ≤ avg a := by
    by_cases h : ∃ x, 0 < eval x a
    · obtain ⟨x,hx⟩ := h
      exact (avg_pos_of_point _ ha x hx).le
    push_neg at h
    rw [show a = 0 from eval_ext fun x => by rw [map_zero]; exact le_antisymm (h x) (ha x),
      map_zero]
  have lo := nonneg (y + mode n * y) (fun x => by
    rw [map_add,map_mul,mode_eval]
    nlinarith [pos x,Real.neg_one_le_sin ((n:ℝ)*x 0)])
  have hi := nonneg (y - mode n * y) (fun x => by
    rw [map_sub,map_mul,mode_eval]
    nlinarith [pos x,Real.sin_le_one ((n:ℝ)*x 0)])
  rw [map_add] at lo
  rw [map_sub] at hi
  change |avg (region.read z (region.constant (mode n) * halfDensity))| ≤ avg y
  rw [map_mul (region.read z),Region.read_const]
  exact abs_le.mpr ⟨by change -avg y ≤ avg (mode n * y); linarith,
    by change avg (mode n * y) ≤ avg y; linarith⟩

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Only two families of double commutators are required. -/
structure MetricSymbol (K : Op D) (M : L → Op D) : Prop extends Labels M where
  position : ∀ f n, Principal K M (smearedHalf f) (smearedHalf (mode n))
  energy : ∀ n, Principal K M surfaceEnergy (smearedHalf (mode n))

variable {K : Op D} {M : L → Op D} {j : D →ₗ[ℂ] E}

def drift (K : Op D) (M : L → Op D) :=
  (((-8/3:ℝ):ℂ)) • move K (M surfaceEnergy)

def conjugateHalf (K : Op D) (M : L → Op D) (f : R) :=
  (((-32/3:ℝ):ℂ)) • move K (M (smearedHalf f))

theorem MetricSymbol.heat (h : MetricSymbol K M) (n : ℕ) :
    move (drift K M) (M (smearedHalf (mode n))) =
      (((n:ℝ)^2:ℝ):ℂ) • M (smearedHalf (mode n)) := by
  rw [drift,smul_move,(h.energy n).rate h.toLabels _ _ (half_gradient n),smul_smul]
  push_cast
  congr 1
  ring

theorem MetricSymbol.momentum (h : MetricSymbol K M) (f : R) (n : ℕ) :
    move (conjugateHalf K M f) (M (smearedHalf (mode n))) =
      (Shear.coef f n:ℂ) • (1 : Op D) := by
  rw [conjugateHalf,smul_move,(h.position f n).constant h.toLabels _ (half_flat f _),smul_smul,
    Shear.coef,mul_comm (mode n)]
  push_cast
  congr 1
  ring

theorem canonical_metric_symbol (u : Interaction) (r : ℝ) : MetricSymbol (H u r 1) mult :=
  ⟨wave_labels,fun _ _ => wave_principal _ _ _ _,fun _ => wave_principal _ _ _ _⟩

theorem MetricSymbol.no_state (h : MetricSymbol K M) (k : Sym j K)
    (q : ∀ f, Sym j (M (smearedHalf f))) (g : Sym j (M surfaceEnergy))
    {s : ℕ} (o : OrderBound j (fun n => M (smearedHalf (mode n))) s)
    {x : D} (hx : ‖j x‖ = 1) : False := by
  have b : Sym j (drift K M) := (k.move g).scale _ (Complex.conj_ofReal _)
  obtain ⟨f,hf⟩ := no_smooth_momentum b (fun n => q (mode n)) h.heat o hx
  exact hf ⟨conjugateHalf K M f,(k.move (q f)).scale _ (Complex.conj_ofReal _),
    fun n _ => h.momentum f n⟩

theorem MetricSymbol.trivial (h : MetricSymbol K M) (k : Sym j K)
    (q : ∀ f, Sym j (M (smearedHalf f))) (g : Sym j (M surfaceEnergy))
    (order : ∀ x n, ‖j (M (smearedHalf (mode n)) x)‖ ≤ ‖j (M halfDensity x)‖) :
    j = 0 := by
  have o : OrderBound j (fun n => M (smearedHalf (mode n))) 0 := by
    intro x
    exact ⟨‖j (M halfDensity x)‖,fun n _ => by simpa only [pow_zero,mul_one] using order x n⟩
  ext x
  change j x = 0
  by_contra ne
  apply h.no_state k q g o (x := ((‖j x‖:ℂ)⁻¹) • x)
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]

#print axioms half_pointwise
#print axioms MetricSymbol.heat
#print axioms MetricSymbol.momentum
#print axioms canonical_metric_symbol
#print axioms MetricSymbol.no_state
#print axioms MetricSymbol.trivial
end ADM.Quantum.NormalField
