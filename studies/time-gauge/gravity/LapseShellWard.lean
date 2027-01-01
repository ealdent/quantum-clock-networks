import LapseShellCharge

/-! # The unavoidable failure of the weak normal-normal bracket

Any fixed multiple of the real, antisymmetrized spatial form is allowed.
The failure exceeds every quadratic envelope on infinitely many edges. -/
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

/-- This is the skew part of D(q⁻¹ dN) evaluated on F_p ψ, F_q ψ.
There is no derivative of the state or of the measure in this expression. -/
def ward (x : State μ F) (v : Ω → Volume) (m : Ω → Flux) (N p q : R) :=
  ∫ z, (m z).skew (v z) N p q * ρ x z ∂μ

def Moment (x : State μ F) (v : Ω → Volume) (m : Ω → Flux) :=
  Integrable (fun z => |(m z).bound| * |(v z).bound| * ρ x z) μ

omit [InnerProductSpace ℂ F] in
theorem ward_bound {x : State μ F} (h : Moment x v m) (β : ℝ) :
    ∃ B ≥ 0, ∀ (k : Index 3) (i : Fin 3) (N p q : R),
    N = modes.C i ∨ N = modes.S₁ i →
    Study.Mode modes (next k i) p → Study.Mode modes k q →
    |β * ward x v m N p q| ≤ B * height k := by
  let b z := |(m z).bound| * |(v z).bound| * ρ x z
  have hb : 0 ≤ ∫ z, b z ∂μ := integral_nonneg fun _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _)
  refine ⟨|β| * 18 * (∫ z, b z ∂μ),by positivity,?_⟩
  intro k i N p q hn hp hq
  have he : |ward x v m N p q| ≤ ∫ z, (18 * height k) * b z ∂μ := by
    rw [←Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (h.const_mul (18 * height k))
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ ρ x z from sq_nonneg _)]
    have hl := mul_le_mul_of_nonneg_right ((m z).skew_bound (v z) hn hp hq)
      (show 0 ≤ ρ x z from sq_nonneg _)
    exact hl.trans_eq (by ring)
  rw [integral_const_mul] at he
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq (by ring)

def Miss (u : Study R (State μ F)) (v : Ω → Volume) (m : Ω → Flux)
    (β C : ℝ) (k : Index 3) := ∃ (i : Fin 3) (N p q : R),
    (N = modes.C i ∨ N = modes.S₁ i) ∧ Study.Mode modes (next k i) p ∧
    Study.Mode modes k q ∧ C * height k^2 < |u.form N p q - β * ward u.ψ.val v m N p q|

theorem anomaly {R₀ b : ℝ} (hl : u.Local modes) (hB : u.Bounded modes R₀)
    (hm : (u.table modes).Mass 0) (hb : 0 < b) (hk : (u.table modes).Contact b)
    (hw : Moment u.ψ.val v m) (β C : ℝ) :
    ∃ᶠ k in cofinite, Miss u v m β C k := by
  obtain ⟨D,hD,hW⟩ := ward_bound hw β
  apply (Study.necessary (by decide) (by decide) hl hB hm hb hk (4*(C+D))).mono
  rintro k ⟨i,hi⟩
  by_contra hn
  have hb (N p q : R) (hN : N = modes.C i ∨ N = modes.S₁ i)
      (hp : Study.Mode modes (next k i) p) (hq : Study.Mode modes k q) :
      |u.form N p q| ≤ (C+D) * height k^2 := by
    have hl := le_of_not_gt (show ¬ C * height k^2 <
        |u.form N p q - β * ward u.ψ.val v m N p q| from
      fun he => hn ⟨i,N,p,q,hN,hp,hq,he⟩)
    have hh : height k ≤ height k^2 := by
      simpa only [pow_one] using pow_le_pow_right₀ (height_one k) (by decide : 1 ≤ 2)
    have he := (hW k i N p q hN hp hq).trans (mul_le_mul_of_nonneg_left hh hD)
    have ht := abs_add_le (u.form N p q - β * ward u.ψ.val v m N p q) (β * ward u.ψ.val v m N p q)
    rw [sub_add_cancel] at ht
    exact ht.trans ((add_le_add hl he).trans_eq (by ring))
  change 4 * (C+D) * height k ^ 2 < _ at hi
  rw [Study.skew_eq] at hi
  have hc := fun p q => hb (modes.C i) p q (.inl rfl)
  have hs := fun p q => hb (modes.S₁ i) p q (.inr rfl)
  linarith only [hi,(abs_le.mp (hc _ _ (.inl rfl) (.inl rfl))).2,
    (abs_le.mp (hc _ _ (.inr rfl) (.inr rfl))).2,
    (abs_le.mp (hs _ _ (.inr rfl) (.inl rfl))).2,
    (abs_le.mp (hs _ _ (.inl rfl) (.inr rfl))).1]

/-- The moment on H_N ψ enters only in bounding the known F_p H_N ψ term.
The lapse label h need never be sent to high frequency. -/
theorem fixed_lapse (hx : u.ψ.val ≠ 0) (h : Position u v)
    (hv : Integrable (fun z => (v z).bound^2 * ρ u.ψ.val z) μ)
    (hd : ∀ N, Study.Pulse modes N →
      Integrable (fun z => (v z).bound^2 * ρ (u.H N u.ψ) z) μ)
    (hs : u.Symmetric modes) {κ : ℝ} (hκ : κ ≠ 0) (hk : Position.Symbol κ u v)
    (hl : u.Local modes) (hw : Moment u.ψ.val v m) (β C : ℝ) :
    ∃ᶠ k in cofinite, Miss u v m β C k := by
  obtain ⟨b,hb,hc⟩ := h.contact hx hκ hs hk
  obtain ⟨R,hR⟩ := h.base_bound hd
  exact anomaly hl hR (h.mass hv) hb hc hw β C

end Torus
#print axioms Torus.ward_bound
#print axioms Torus.anomaly
#print axioms Torus.fixed_lapse
end ADM.LapseShell
