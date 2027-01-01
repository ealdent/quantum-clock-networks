import NormalResolveCost
import NormalForceGravity
import NormalMatterNoGo

/-! # An obstruction on one state with no common distribution order and only one translation -/
noncomputable section
namespace ADM.Quantum.NormalField.Resolution
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
open TorusSpace Wheeler HJ Weight Shear Weak
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000
variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {j : D →ₗ[ℂ] E} {B P Q T : Op D} {x z w : D} {a b : ℝ}

/-- The same vector is used throughout. The other vectors on the domain
can have any order of growth. Even a cofinal subsequence suffices. -/
def Mild (j : D →ₗ[ℂ] E) (A : ℕ → Op D) (x : D) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, ∃ k ≥ d, Tests A x k ∧
    ‖j (A (frequencies.seq k) x)‖ ≤ C * rate k ^ k

theorem mild_of_order {A : ℕ → Op D} {s : ℕ} {C : ℝ}
    (h : ∀ n : ℕ, 0 < n → ‖j (A n x)‖ ≤ C * (n:ℝ)^s)
    (v : ∀ k, Tests A x k) : Mild j A x := by
  refine ⟨|C|,abs_nonneg _,fun d => ⟨max d s,le_max_left _ _,v _,?_⟩⟩
  refine (h _ (frequencies.pos _)).trans ?_
  exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (rate_ge _) (le_max_right _ _))
    (by positivity) (abs_nonneg _)

theorem no_mild {A : ℕ → Op D} (q : ∀ n, Sym j (A n)) (s : Sym j B) (p : Sym j P)
    (heat : ∀ n : ℕ, move B (A n) = (((n:ℝ)^2:ℝ):ℂ) • A n)
    (translation : ∀ n, move P (A n) = (coef fixed n:ℂ) • (1:Op D))
    (hx : ‖j x‖ = 1) (h : Mild j A x) : False := by
  obtain ⟨C,hc,m⟩ := h
  obtain ⟨d,hd⟩ := exists_nat_gt (C + 3*‖j (B x)‖ + 2*‖j (P x)‖)
  obtain ⟨k,hk,g,w⟩ := m d
  exact w.not_gt (exceeds k (q _) s p (heat _) (translation _) hx g hc
    (hd.trans_le (Nat.cast_le.mpr hk)))

theorem matter {K : Op D} {M : L → Op D} {u : Interaction}
    (d : MatterDynamics K M u) (r : (setup K M).Realized j)
    (q : ∀ f, Sym j (M (fieldTest f))) (hx : ‖j x‖ = 1)
    (h : Mild j (fun n => M (fieldTest (mode n))) x) : False := by
  have p := (((setup K M).clock_sym r).move (q fixed)).scale ((2:ℝ):ℂ) (Complex.conj_ofReal _)
  refine no_mild (fun n => q (mode n)) ((setup K M).squeeze_sym r) p d.heat ?_ hx h
  intro n
  change move (((2:ℝ):ℂ) • momentum K M fixed) _ = _
  rw [smul_move,d.canonical,smul_smul,coef,mul_comm (mode n),Complex.ofReal_mul]

theorem gravity {ρ : Positions D} {K : Op D} {M : L → Op D} {Y : R → Op D} {a : L}
    (d : ForceData ρ K M a) (y : VolumeReadout ρ K Y)
    (k : Sym j K) (m : ∀ p, Probe p → Sym j (M p)) (q : ∀ f, Sym j (Y f))
    (hx : ‖j x‖ = 1) (h : Mild j (fun n => Y (mode n)) x) : False := by
  obtain ⟨F,hF,b⟩ := d.gradient k m
  exact no_mild (fun n => q (mode n))
    ((k.move b).scale (((-8/3:ℝ):ℂ)) (Complex.conj_ofReal _))
    ((k.move (q fixed)).scale (((-32/3:ℝ):ℂ)) (Complex.conj_ofReal _))
    (y.heat hF) (y.momentum fixed) hx h
#print axioms mild_of_order
#print axioms no_mild
#print axioms matter
#print axioms gravity
end ADM.Quantum.NormalField.Resolution
