import TorusSpacetimeBase

/-! # Physical momentum force with the full Ricci and lapse Hessian terms -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000


namespace Leaf
variable (f : Leaf) (Λ : R)

/-- Normal derivative of the contravariant density before adding the shift. -/
def force : Tensor R :=
  (-2 : R) • act f.A f.w.P +
    f.m.v • (ADM.both f.m.b f.D - (f.d+2*Λ) • f.m.b)

theorem AP : act f.A f.w.P =
    f.m.w • (ADM.both f.w.P f.m.q - (half R * f.m.tau f.w) • f.w.P) := by
  rw [A,f.diag_L,L,scale_act,sub_act,scale_act,delta_act,act_assoc,both_act,sym_transpose f.w.sym]

theorem force_sym : Sym (f.force Λ) := by
  intro i j
  simp only [force,AP,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,both_sym _ f.m.sq i j,
    both_sym _ f.D_sym i j,f.w.sym i j,f.m.sb i j]

theorem ibp (T : Tensor R) :
    avg (dot (grad chart f.N) (f.m.divP T)) = -avg (pair T f.Hess) := by
  have h : avg (chart.div (applyVec T (grad chart f.N))) = 0 :=
    total_derivative integral _
  rw [div_apply,dot_comm] at h
  rw [Metric.divP,dot_add,Hess,pair_sub,contract_conn,map_add,map_sub]
  rw [map_add] at h
  linarith

theorem current {B : Tensor R} (hb : Sym B) :
    avg (dot (grad chart f.N) (f.m.current (f.m.change (ADM.both f.m.b B)))) =
      -avg (f.m.v * (pair B (ADM.both f.m.b f.Hess) - pair B f.m.b * pair f.m.b f.Hess)) := by
  rw [f.m.current_divP (both_sym _ hb),f.ibp,scale_pair,sub_pair,scale_pair,
    pair_comm (ADM.both _ _),pair_both _ _ _ f.m.sb,pair_both _ f.m.q B f.m.sb,
    Response.Fourth.inverse_lower]

private theorem lowered_pair {q P H : Tensor R} (hq : Sym q) (hp : Sym P) (hh : Sym H) :
    pair P (loweredChange q P H 0) = 2 * pair H (ADM.both P q) := by
  rw [loweredChange,zero_act,zero_add,pair_add,ADM.both_act,sym_transpose hp]
  have h₁ : pair P (act H (act P (transpose q))) = pair H (act P (act q P)) := by
    rw [pair_act_right,transpose_act,transpose_transpose,sym_transpose hp,pair_comm]
  have h₂ : pair P (act q (act P (transpose H))) = pair H (act P (act q P)) := by
    rw [pair_act,pair_act,sym_transpose hq,sym_transpose hp,sym_transpose hh,pair_comm]
  rw [h₁,h₂,two_mul]

structure Vacuum (Λ₀ : ℝ) : Prop where
  field : f.w.φ = 0
  matter : f.w.ρ = 0
  potential : f.w.V = 0
  scalar : f.m.energy f.w (minimal Λ₀) = 0
  vector : f.m.divP f.w.P = 0

variable {f} {Λ₀ : ℝ}

theorem Vacuum.energy (h : f.Vacuum Λ₀) :
    f.m.w * f.m.kinetic f.w (minimal Λ₀) = -(f.m.v * (2*constR R Λ₀ - f.m.ric)) := by
  have hz : outer (grad chart f.w.φ) (grad chart f.w.φ) = 0 := by
    funext i j
    simp [outer,grad,h.field]
  have he := h.scalar
  simp only [Metric.energy,h.potential,Metric.normGrad,hz,pair_zero,h.matter,
    zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,show (minimal Λ₀).Λ = Λ₀ from rfl] at he
  exact eq_neg_of_add_eq_zero_left he

theorem Vacuum.local_part (h : f.Vacuum Λ₀) {B : Tensor R} (hb : Sym B) :
    f.m.localPart f.w (minimal Λ₀) (ADM.both f.m.b B) 0 0 0 =
      2 * pair B (act f.A f.w.P) +
      f.m.v * ((2*constR R Λ₀ - f.m.ric) * pair B f.m.b +
        pair B (ADM.both f.m.b (ricci chart f.m.G))) := by
  have hz : outer (grad chart f.w.φ) (grad chart f.w.φ) = 0 := by
    funext i j
    simp [outer,grad,h.field]
  have he := h.energy
  have hh : (2:R)*constR R (minimal Λ₀).lam = 1 := two_half
  rw [AP,pair_mul,pair_sub,pair_mul,Metric.localPart,Metric.dK,Metric.dw,Metric.dv,
    pair_both _ _ _ f.m.sb,Response.Fourth.inverse_lower]
  simp only [h.potential,Metric.normGrad,hz,pair_zero,h.matter,zero_pow (by decide : 2 ≠ 0),
    mul_zero,add_zero,zero_pair,zero_add,sub_zero,hh,one_mul,
    show (minimal Λ₀).Λ = Λ₀ from rfl,both_cancel _ _ f.m.reverse,
    lowered_pair f.m.sq f.w.sym hb,pair_comm (ADM.both _ _) (ricci chart f.m.G),pair_both _ (ricci chart f.m.G) B f.m.sb]
  apply eval_ext
  intro x
  have he' := congrArg (eval x) he
  simp only [map_mul,map_add,map_sub,map_neg,map_ofNat,show eval x (half R) = 1/2 from rfl]
    at he' ⊢
  linear_combination -(eval x (pair B f.m.b))/2 * he'

theorem Vacuum.balance (h : f.Vacuum Λ₀) {B : Tensor R} (hb : Sym B) :
    avg (pair (f.N • f.force (constR R Λ₀)) B) =
      -TorusModuli.Hamilton.Force.normalPart f.m f.w (minimal Λ₀) f.N B := by
  have hs := f.m.first_smeared f.w (minimal Λ₀) integral f.N (ADM.both f.m.b B) 0
  have h0 : grad chart 0 = 0 := funext fun _ => map_zero _
  have hd (V : Vec R) : dot (0:Vec R) V = 0 := by simp [dot]
  simp only [integral,h0,hd,mul_zero,add_zero,h.local_part hb] at hs
  rw [TorusModuli.Hamilton.Force.normalPart,hs,map_add,f.current hb,← map_neg,← map_add,← map_neg]
  apply congrArg avg
  rw [scale_pair,pair_comm _ B]
  simp only [force,d,D,pair_add,pair_sub,pair_mul,both_sub,both_mul,Metric.ric]
  apply eval_ext
  intro x
  have en := congrArg (eval x) f.unit
  simp only [map_mul,map_one,map_add,map_neg,map_sub,map_ofNat] at en ⊢
  linear_combination (eval x f.m.v * (eval x (pair B (ADM.both f.m.b f.Hess)) -
    eval x (pair B f.m.b) * eval x (pair f.m.b f.Hess))) * en

end Leaf

#print axioms Leaf.Vacuum.balance

#print axioms Leaf.current
#print axioms Leaf.force_sym

end ADM.Quantum.TorusAtlas.Spacetime
