import TorusUncertaintyRadial

/-! # A gauge-invariant obstruction on the neutral tensor tower -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Uncertainty
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace Real ENNReal
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
namespace Standing
open ADM.Gowdy
open ADM.Gowdy.Weyl (H₂ Unitary₂ phase phase_norm W W_mul W₂ vacuum₂ ket₂ pair_ket₂
  fourier fourier_W)
open ADM.Gowdy.Position₂ (Config observe base)
open ADM.Gowdy.Physical (Sector Local)
open HJ.Flow.DeSitter hiding Sector
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 4096

variable (e : Torus.Catalog)
open LatticeAtlas (coefficient)

/-- Circumscribed disk of the two real standing-wave windows at one site.
    This enlargement also accepts all translates of the original square. -/
def disk (t : ℝ) (i : ℕ) := Real.sqrt 2 * radius t (Torus.idx (e i) 0)

theorem disk_pos {t : ℝ} (ht : 0 < t) (i : ℕ) : 0 < disk e t i :=
  mul_pos (by positivity) (radius_pos ht _)

theorem disk_limit (t : ℝ) : Tendsto (disk e t) atTop (𝓝 0) := by
  have hi : Function.Injective (fun i => Torus.idx (e i) 0) := by
    intro i j h
    exact e.injective (congrArg LatticeAtlas.site h)
  have h := (envelope_sum.comp_injective hi).tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop] at h
  simpa only [mul_zero] using (h.const_mul t).const_mul (Real.sqrt 2)

/-- The invariant disks are necessary tests for membership even after an
    arbitrary choice of origins for the two-quadrature pairs. -/
theorem chart_disks {s t : ℝ} {d : State} (hd : Ball s t d) (i : ℕ) :
    (coefficient d.2.1.2 (Torus.idx (e i) 0))^2 +
      (coefficient d.2.1.2 (Torus.idx (e i) 1))^2 < (disk e t i)^2 ∧
    (coefficient d.2.2.2 (Torus.idx (e i) 0))^2 +
      (coefficient d.2.2.2 (Torus.idx (e i) 1))^2 < (disk e t i)^2 := by
  have h₀ := chart_widths hd (Torus.idx (e i) 0)
  have h₁ := chart_widths hd (Torus.idx (e i) 1)
  have aux {a b : ℝ} (ha : |a| < radius t (Torus.idx (e i) 0))
      (hb : |b| < radius t (Torus.idx (e i) 1)) : a^2 + b^2 < (disk e t i)^2 := by
    change |b| < radius t (Torus.idx (e i) 0) at hb
    have ha' := pow_lt_pow_left₀ ha (abs_nonneg _) (show (2:ℕ) ≠ 0 by decide)
    have hb' := pow_lt_pow_left₀ hb (abs_nonneg _) (show (2:ℕ) ≠ 0 by decide)
    rw [sq_abs] at ha' hb'
    rw [disk,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  exact ⟨aux h₀.1 h₁.1,aux h₀.2 h₁.2⟩

def neutralScore (σ : Expectation (Torus.fixed e)) (a b t : ℝ) (i : ℕ) :=
  σ.read ((positionSquare e i a).cut (Iic ((disk e t i)^2))) +
  σ.read ((momentumSquare e i b).cut (Iic ((disk e t i)^2)))

theorem neutral_bound (σ : Expectation (Torus.fixed e)) {a b h t : ℝ}
    (hh : h ≠ 0) (ht : 0 < t) (hab : a*b = h) (i : ℕ) :
    neutralScore e σ a b t i ≤ 1 + disk e t i * Real.sqrt (2/(π*|h|)) := by
  subst h
  have hd := disk_pos e ht i
  refine (radial_bound e i σ hh hd.le hd.le).trans_eq ?_
  rw [excess,show 2 * disk e t i * disk e t i / (π * |a*b|) =
    (disk e t i)^2 * (2/(π*|a*b|)) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hd.le]

theorem neutral_uniform {h t ε : ℝ} (hh : h ≠ 0) (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (σ : Expectation (Torus.fixed e)) (a b : ℝ), a*b = h →
      neutralScore e σ a b t i < 1 + ε := by
  have hc := (disk_limit e t).mul_const (Real.sqrt (2/(π*|h|)))
  rw [zero_mul] at hc
  filter_upwards [hc.eventually (gt_mem_nhds hε)] with i hi
  intro σ a b hab
  exact (neutral_bound e σ hh ht hab i).trans_lt (add_lt_add_left hi _)

theorem neutral_limsup {a b : ℕ → ℝ} {h t : ℝ} (hh : h ≠ 0) (ht : 0 < t)
    (hab : ∀ i, a i * b i = h) (σ : ℕ → Expectation (Torus.fixed e)) :
    limsup (fun i => neutralScore e (σ i) (a i) (b i) t i) atTop ≤ 1 := by
  have hc := ((disk_limit e t).mul_const (Real.sqrt (2/(π*|h|)))).const_add (1:ℝ)
  rw [zero_mul,add_zero] at hc
  refine (limsup_le_limsup (v:=fun i => 1 + disk e t i * Real.sqrt (2/(π*|h|)))
    (Eventually.of_forall (fun i => neutral_bound e (σ i) hh ht (hab i) i))
    (isCoboundedUnder_le_of_le atTop (x:=0) ?_) hc.isBoundedUnder_le).trans_eq hc.limsup_eq
  intro i
  exact add_nonneg ((σ i).probability _ measurableSet_Iic).1
    ((σ i).probability _ measurableSet_Iic).1

#print axioms disk_limit
#print axioms chart_disks
#print axioms neutral_bound
#print axioms neutral_uniform
#print axioms neutral_limsup
end Standing
end ADM.Quantum.TorusAtlas.Uncertainty
