import LapseShellProbe

/-! # The actual spatial shift for the smaller list of test lapses -/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
open TorusSpace Quantum Quantum.LocalHessian
open Quantum.LatticeTT (mean_product d_sine d_cosine phase_quarter)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
namespace Torus
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {u : Study R (State μ F)} {v : Ω → Volume} {m : Ω → Flux}

namespace Face
variable {d : ℕ} {f : Face d}

/-- The nonzero component of L dM − M dL. -/
def factor (f : Face d) (i : Fin d) : R := f.primary * f.other i

theorem factor_bound (f : Face d) (i : Fin d) (x : Point) : |eval x (f.factor i)| ≤ 8 := by
  rw [factor,f.product i,map_mul,map_mul,abs_mul,abs_mul]
  have h := f.cap i x
  have hl : |eval x (1 + cs (f.axis i))| ≤ 2 := by
    rw [map_add,map_one,cs_eval]
    exact (abs_add_le _ _).trans (by linarith [Real.abs_cos_le_one (x (f.axis i)),abs_one (α:=ℝ)])
  have hh := mul_le_mul (mul_le_mul h hl (abs_nonneg _) (by norm_num)) h
    (abs_nonneg _) (by norm_num)
  exact hh.trans (by norm_num)

/-- The weak spatial operator uses one column of the densitized inverse metric. -/
def change (f : Face d) (b : Flux) (i : Fin d) (p : R) : ℝ :=
  -(∑ j : I, b.J j (f.axis i) (chart.d j p * f.factor i))

def skew (f : Face d) (v : Volume) (b : Flux) (i : Fin d) (p q : R) : ℝ :=
  (v.A p * f.change b i q - f.change b i p * v.A q)/2

def spatial (f : Face d) (v : Ω → Volume) (m : Ω → Flux) (x : State μ F)
    (i : Fin d) (p q : R) : ℝ :=
  ∫ z, f.skew (v z) (m z) i p q * ρ x z ∂μ

def Bracket (f : Face d) (u : Study R (State μ F)) (v : Ω → Volume) (m : Ω → Flux)
    (β : ℝ) := ∀ i p q, f.pulses.form u i p q = β * f.spatial v m u.ψ.val i p q

theorem change_bound (f : Face d) (b : Flux) (i : Fin d) {k : Index d} {p : R}
    (h : Study.Mode f.waves k p) :
    |f.change b i p| ≤ 24 * |b.bound| * height k := by
  have hl (j : I) :
      |b.J j (f.axis i) (chart.d j p * f.factor i)| ≤ |b.bound| * (height k * 8) := by
    apply b.le
    intro x
    rw [map_mul,abs_mul]
    exact mul_le_mul (f.size k ▸ mode_grad (k:=f.embed k) h j x)
      (f.factor_bound i x) (abs_nonneg _) (height_pos k).le
  rw [change,abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hl j).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change (↑(Fintype.card (Fin 3)):ℝ)*_ ≤ _
  rw [Fintype.card_fin]
  norm_num
  linarith

theorem skew_bound (f : Face d) (v : Volume) (b : Flux) (i : Fin d) {k : Index d} {p q : R}
    (hp : p = f.pulses.w.s k ∨ p = f.pulses.w.s (next k i))
    (hq : q = f.pulses.w.c k ∨ q = f.pulses.w.c (next k i)) :
    |f.skew v b i p q| ≤ 48 * (|b.bound| * |v.bound|) * height k := by
  have ht := height_one k
  have hu (l : Index d) (hl : l = k ∨ l = next k i) (a : R) (h : Study.Mode f.waves l a) :
      |v.A a| ≤ |v.bound| ∧ |f.change b i a| ≤ 48 * |b.bound| * height k := by
    refine ⟨v.entry (k:=f.embed l) h,(f.change_bound b i h).trans ?_⟩
    have hd : height l ≤ 2 * height k := by
      rcases hl with rfl|rfl
      · linarith
      · rw [height_next]; linarith
    exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 24 * |b.bound|)).trans_eq (by ring)
  have hP : |v.A p| ≤ |v.bound| ∧ |f.change b i p| ≤ 48 * |b.bound| * height k := by
    rcases hp with rfl|rfl
    · exact hu _ (.inl rfl) _ (.inr rfl)
    · exact hu _ (.inr rfl) _ (.inr rfl)
  have hQ : |v.A q| ≤ |v.bound| ∧ |f.change b i q| ≤ 48 * |b.bound| * height k := by
    rcases hq with rfl|rfl
    · exact hu _ (.inl rfl) _ (.inl rfl)
    · exact hu _ (.inr rfl) _ (.inl rfl)
  rw [skew,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply div_le_iff₀ (by norm_num : (0:ℝ) < 2) |>.mpr
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hP.1 hQ.2 (abs_nonneg _) (abs_nonneg _))
      (mul_le_mul hP.2 hQ.1 (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem spatial_le {β : ℝ} (h : f.Bracket u v m β) (hm : Moment u.ψ.val v m) :
    ∃ C, f.pulses.Spatial u 1 C := by
  let b z := |(m z).bound| * |(v z).bound| * ρ u.ψ.val z
  refine ⟨|β| * 48 * (∫ z, b z ∂μ),?_⟩
  intro k i p q hp hq
  rw [h,pow_one,abs_mul]
  have he : |f.spatial v m u.ψ.val i p q| ≤ ∫ z, (48 * height k) * b z ∂μ := by
    rw [←Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hm.const_mul (48 * height k))
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ ρ u.ψ.val z from sq_nonneg _)]
    have hl := mul_le_mul_of_nonneg_right (f.skew_bound (v z) (m z) i hp hq)
      (show 0 ≤ ρ u.ψ.val z from sq_nonneg _)
    exact hl.trans_eq (by ring)
  rw [integral_const_mul] at he
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq (by ring)

open Wheeler
theorem change_ADM (f : Face d) (z : Q) (i : Fin d) (p : R) :
    region.calculus.value z ((deform f.primary (f.pulses.M i)).S (smearedVolume p)) =
      f.change (Smooth.weight z) i p := by
  have hw (j : I) : Metric.wedge chart f.primary (f.pulses.M i) j =
      if j = f.axis i then f.factor i else 0 := f.wedge i j
  rw [deform_volume,volume_value,change]
  change -avg _ = -(∑ j, avg (chart.d j p * f.factor i * ((g z).b j (f.axis i) * (g z).v)))
  simp only [Electric.Chart.dir,Metric.metricShift,applyVec,hw,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_mul,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

end Face
end Torus
#print axioms Torus.Face.change_ADM
#print axioms Torus.Face.spatial_le
end ADM.LapseShell
