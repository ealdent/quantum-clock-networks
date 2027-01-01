import LapseShellPhysical

/-! # Positive volume and metric remove two extraneous moment hypotheses -/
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

namespace Volume
variable (A : Volume)

/-- This holds for every nonnegative volume measure. -/
def Positive : Prop := ∀ p, (∀ x, 0 ≤ eval x p) → 0 ≤ A.A p

theorem cap (ha : A.Positive) {p : R} {k : Index 3} (h : Study.Mode modes k p) :
    |A.A p| ≤ A.A 1 := by
  have hu := ha (1-p) (fun x => by
    rw [map_sub,map_one]
    exact sub_nonneg.mpr (abs_le.mp (mode_bound h x)).2)
  have hl := ha (1+p) (fun x => by
    rw [map_add,map_one]
    linarith [(abs_le.mp (mode_bound h x)).1])
  rw [map_sub] at hu
  rw [map_add] at hl
  exact abs_le.mpr ⟨by linarith only [hl],sub_nonneg.mp hu⟩

end Volume

theorem Position.automatic_back (h : Position u v) (hp : ∀ z, (v z).Positive) :
    ∃ R, u.Bounded modes R := by
  apply Study.bounded
  intro N hN
  refine ⟨‖u.base N 1‖,?_⟩
  intro k p hk
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [←rho_norm,←rho_norm]
  refine integral_mono_ae (rho_int _) (rho_int _) ?_
  filter_upwards [rho_weight (h.back N hN p),rho_weight (h.back N hN 1)] with z hz hu
  rw [hz,hu]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ((v z).cap (hp z) hk) 2

theorem Position.linear (h : Position u v) (p q : R) :
    u.velocity 1 (p+q) = u.velocity 1 p + u.velocity 1 q := by
  have eq₁ : (⟨u.F (p+q) u.ψ.val,u.keeps (p+q)⟩ : u.D) =
      ⟨u.F p u.ψ.val,u.keeps p⟩ + ⟨u.F q u.ψ.val,u.keeps q⟩ := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [h.mark (p+q),h.mark p,h.mark q,
      Lp.coeFn_add (u.F p u.ψ.val) (u.F q u.ψ.val)] with z hpq hp hq he
    change u.F (p+q) u.ψ.val z = (u.F p u.ψ.val + u.F q u.ψ.val) z
    rw [he,Pi.add_apply,hpq,hp,hq,map_add,Complex.ofReal_add,add_smul]
  have eq₂ : u.base 1 (p+q) = u.base 1 p + u.base 1 q := by
    apply Lp.ext
    have hb := h.back 1 (.inl rfl)
    filter_upwards [hb (p+q),hb p,hb q,Lp.coeFn_add (u.base 1 p) (u.base 1 q)]
      with z hpq hp hq he
    rw [he,Pi.add_apply,hpq,hp,hq,map_add,Complex.ofReal_add,add_smul]
  unfold Study.velocity Study.hit
  rw [eq₁,map_add,eq₂]
  abel

namespace Flux
variable (b : Flux)

def trace := ∑ i, b.J i i 1

def Positive : Prop := 0 ≤ b.trace ∧ ∀ i j p (B : ℝ),
    (∀ x, |eval x p| ≤ B) → |b.J i j p| ≤ b.trace * B

def traceBound (h : b.Positive) : Flux where
  J := b.J
  bound := b.trace
  le i j p B hp := by rw [abs_of_nonneg h.1]; exact h.2 i j p B hp

theorem constant (N : R) : b.change N 1 = 0 := by
  simp only [change,Derivation.map_one_eq_zero,zero_mul,map_zero,Finset.sum_const_zero,neg_zero]

theorem diagonal (i : Fin 3) :
    b.change (cs i) (cs i) + b.change (sn i) (sn i) = -b.J i i 1 := by
  have hc (j k : I) : chart.d j (cs i) * chart.d k (cs i) =
      if j = i then if k = i then sn i ^ 2 else 0 else 0 := by
    rw [d_cs,d_cs]
    split_ifs <;> ring
  have hs (j k : I) : chart.d j (sn i) * chart.d k (sn i) =
      if j = i then if k = i then cs i ^ 2 else 0 else 0 := by
    rw [d_sn,d_sn]
    split_ifs <;> simp [sq]
  simp only [change,hc,hs,apply_ite,map_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [←neg_add,←map_add,TorusSpace.circle]

theorem diagonal_skew (A : Volume) (i : Fin 3) :
    b.skew A (cs i) 1 (cs i) + b.skew A (sn i) 1 (sn i) =
    -A.A 1 * b.J i i 1 / 2 := by
  simp only [skew,constant,zero_mul,sub_zero,←add_div,←mul_add,diagonal,mul_neg,neg_mul]

end Flux
end Torus
#print axioms Torus.Position.automatic_back
#print axioms Torus.Position.linear
#print axioms Torus.Flux.diagonal_skew
end ADM.LapseShell
