import GraphKinematicsDetect

/-! # Turning the two unshifted Fourier rays into every offset test

Only the n⁶ value and n⁴ response estimates for the original modes are inputs.
The offset carrier uses n⁶ at frequency n+m, including at n = 0.
-/
noncomputable section
namespace ADM.GraphKinematics.Curvature
open Filter MeasureTheory
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

variable {a z u : ℕ → ℂ} {B : ℝ}

private theorem rescale (n m r : ℕ) (w : ℂ) :
    ((n:ℂ) / (n + (m:ℂ)))^r * (((n+m:ℕ):ℂ)^r * w) = (n:ℂ)^r * w := by
  by_cases h : n+m = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    cases r <;> simp
  have hn : ((n+m:ℕ):ℂ) ≠ 0 := by exact_mod_cast h
  rw [←mul_assoc,←mul_pow,←Nat.cast_add,div_mul_cancel₀ _ hn]

theorem offset_bound (m r : ℕ) (h : ∀ n : ℕ, ‖(n:ℂ)^r * u n‖ ≤ B) (n : ℕ) :
    ‖(n:ℂ)^r * u (n+m)‖ ≤ B := by
  have ht : ‖(n:ℂ) / (n + (m:ℂ))‖ ≤ 1 := by
    rw [norm_div,←Nat.cast_add,Complex.norm_natCast,Complex.norm_natCast,Nat.cast_add]
    exact div_le_one_of_le₀ (by simp) (by positivity)
  rw [←rescale n m r,norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) ht)).trans (h (n+m))

theorem offset (m r : ℕ) (h : ∀ n : ℕ, ‖(n:ℂ)^r * u n‖ ≤ B)
    (ht : Tendsto (fun n : ℕ => (n:ℂ)^r * u n - Marker.atoms a z n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℂ)^r * u (n+m) -
      Marker.atoms (fun i => a i * z i ^ m) z n) atTop (𝓝 0) := by
  have he (n : ℕ) : Marker.atoms a z (n+m) =
      Marker.atoms (fun i => a i * z i ^ m) z n := by
    apply tsum_congr
    intro i
    rw [add_comm n m,pow_add,mul_assoc]
  have hp : Tendsto (fun n : ℕ => ((n:ℂ)/(n+(m:ℂ)))^r - 1) atTop (𝓝 0) := by
    simpa using ((tendsto_natCast_div_add_atTop (m:ℂ)).pow r).sub_const 1
  have hz := hp.zero_mul_isBoundedUnder_le (g:=fun n => ((n+m:ℕ):ℂ)^r * u (n+m))
    ⟨B,eventually_map.mpr (Eventually.of_forall fun n => h (n+m))⟩
  have hl := hz.add (ht.comp (tendsto_add_atTop_nat m))
  rw [add_zero] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [sub_mul,one_mul,rescale,he]
  abel

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    {s : Positions D (Lp ℂ 2 μ)} {d : D → Lp ℂ 2 μ}

/-- The two linear tests here have no normalization and no frequency offsets. -/
structure Rays (P : Mode.Sector s d) (z a b : Ω → ℕ → ℂ) where
  neg : ℕ → D
  pos : ℕ → D
  B : Ω → ℝ
  finite : ∀ p, MemLp (fun x => ‖P.ev x p‖ * B x ^ 2) 2 μ
  bound : ∀ᵐ x ∂μ, ∀ n : ℕ, ‖(n:ℂ)^6 * P.ev x (neg n)‖ ≤ B x ∧
    ‖(n:ℂ)^6 * P.ev x (pos n)‖ ≤ B x ∧ ‖(n:ℂ)^4 * P.der x (neg n)‖ ≤ B x ∧
    ‖(n:ℂ)^4 * P.der x (pos n)‖ ≤ B x
  modes : ∀ᵐ x ∂μ, Marker.Sideband 0 (z x) (a x) (b x)
    (fun n : ℕ => (n:ℂ)^6 * P.ev x (neg n)) (fun n : ℕ => (n:ℂ)^4 * P.der x (neg n))
    (fun n : ℕ => (n:ℂ)^6 * P.ev x (pos n)) (fun n : ℕ => (n:ℂ)^4 * P.der x (pos n))

private theorem drop_six (n : ℕ) (w : ℂ) :
    (Mode.dropTwo n:ℂ) * ((n:ℂ)^6 * w) = (n:ℂ)^4 * w := by
  by_cases hn : n = 0
  · simp [hn]
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  simp only [Mode.dropTwo,Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_natCast]
  field_simp

variable {P : Mode.Sector s d} {z a b : Ω → ℕ → ℂ}

def Rays.carrier (w : Rays P z a b) (m : ℕ) : Mode.Carrier P z a b m where
  A n := (n:ℂ)^6 • w.neg n
  C n := (n:ℂ)^6 • w.pos (n+m)
  B := w.B
  finite := w.finite
  bound := by
    filter_upwards [w.bound] with x hx
    intro n
    simp only [map_smul,smul_eq_mul,drop_six]
    exact ⟨(hx n).1,offset_bound (u:=fun k => P.ev x (w.pos k)) m 6 (fun k => (hx k).2.1) n,
      (hx n).2.2.1,offset_bound (u:=fun k => P.der x (w.pos k)) m 4
        (fun k => (hx k).2.2.2) n⟩
  modes := by
    filter_upwards [w.bound,w.modes] with x hx hm
    simp only [map_smul,smul_eq_mul,drop_six]
    refine ⟨hm.norm,hm.injective,hm.sa,hm.sb,hm.negQ,hm.negD,?_,?_⟩
    · apply offset (u:=fun k => P.ev x (w.pos k)) m 6 (fun k => (hx k).2.1)
      simpa using hm.posQ
    · apply offset (u:=fun k => P.der x (w.pos k)) m 4 (fun k => (hx k).2.2.2)
      simpa using hm.posD

#print axioms offset_bound
#print axioms offset
#print axioms Rays.carrier
end ADM.GraphKinematics.Curvature
