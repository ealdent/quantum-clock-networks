import TensorTailFactor

/-! # Failure of convergence of the actual finite sums in mixed jets

The comparison family need only agree with the truncated expressions
on the zero-scalar slice. In particular, no exchange of a series with
configuration derivatives is assumed. -/
noncomputable section
namespace ADM.Quantum.Response.Order.TensorSeries
open TorusSpace Wheeler HJ Gradient Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1100000

open Finset Retarded

variable {c x : ℝ} {G : Q → ℂ} {F : ℕ → Q → ℂ}

theorem Multiplier.phase_path (P : Taylor.Phase) (t : ℝ) :
    Multiplier (fun z => Complex.exp (P.value (path z t))) := by
  have e : (fun z => P.value (path z t)) = (pre t (P.op seed)).val := by
    funext z
    rw [pre_at,P.mult,seed_apply,mul_one]
  exact (show Multiplier (fun z => P.value (path z t)) by
    rw [e]; exact Multiplier.wave _).cexp

theorem Multiplier.one : Multiplier (fun _ => 1) :=
  (show seed.val = fun _ => 1 from funext seed_apply) ▸ Multiplier.wave seed

private theorem add_second {p : Q → ℂ} {v w : Fields J} {d : ℂ}
    (hG : Multiplier G) (hp : HJ.Jet p v w 0 d) :
    secondAt (fun z => G z + p z) v w = secondAt G v w + d := by
  have e : firstAt (fun z => G z + p z) w =
      fun z => firstAt G w z + firstAt p w z :=
    funext fun z => ((hG.first w z).add (hp.first z)).deriv
  rw [secondAt,e]
  exact ((hG.mixed v w).hasDerivAt.add hp.second).deriv

/-- A condition on scalar values, with order n including the term of degree n. -/
def Truncates (c x : ℝ) (G : Q → ℂ) (F : ℕ → Q → ℂ) : Prop :=
  ∀ n z, phi z = 0 →
    F n z = G z * ∑ i ∈ range (n+1), (x:ℂ)^i * (packet c i).val z

theorem Matches.truncates (h : Matches c F) (x : ℝ) (G : Q → ℂ) :
    Truncates c x G (fun n z => G z * ∑ i ∈ range (n+1), (x:ℂ)^i * F i z) := by
  intro n z hz
  simp only [h _ z hz]

namespace Truncates

theorem mixed (hF : Truncates c x G F) (hG : Multiplier G)
    {v w : Tensor R} (hv : Sym v) (hw : Sym w) (n : ℕ) :
    secondAt (F n) (pack (v,0)) (pack (w,0)) =
      secondAt G (pack (v,0)) (pack (w,0)) +
        ∑ i ∈ range n, (x:ℂ)^(i+1) * secondAt
          (fun z => G z * (packet c (i+1)).val z) (pack (v,0)) (pack (w,0)) := by
  let f (i : ℕ) (z : Q) := (x:ℂ)^(i+1) * (G z * (packet c (i+1)).val z)
  let D (i : ℕ) := (x:ℂ)^(i+1) * secondAt
    (fun z => G z * (packet c (i+1)).val z) (pack (v,0)) (pack (w,0))
  have e : ∀ z, phi z = 0 → F n z = G z + ∑ i ∈ range n, f i z := by
    intro z hz
    rw [hF n z hz,sum_range_succ',packet_zero,seed_apply,pow_zero,mul_one,mul_add,
      mul_one,add_comm,Finset.mul_sum]
    apply congrArg (G z + ·)
    exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
  have hf (i : ℕ) : HJ.Jet (f i) (pack (v,0)) (pack (w,0)) 0 (D i) := by
    have h := hG.jet (packet_jet c (pack (v,0)) (pack (w,0)) i)
    rw [show D i = (x:ℂ)^(i+1) * (G background *
      (Complex.I * (region.calculus.pair (hessianAt background (tail c i) (pack (v,0)))
        (pack (w,0)) : ℂ))) by unfold D; rw [h.second_value]]
    simpa only [mul_zero] using h.scale ((x:ℂ)^(i+1))
  have hs := HJ.Jet.sum (range n) f (fun _ => 0) D (fun i _ => hf i)
  rw [sum_const_zero] at hs
  rw [secondAt_congr (g := fun z => G z + ∑ i ∈ range n, f i z) e hv hw]
  exact add_second hG hs

theorem no_limit (hF : Truncates c x G F) (hc : c ≠ 0) (hx : 0 < x)
    (hG : Multiplier G) (hne : G background ≠ 0) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
      linearShifts.mkQ (polarizedMode k a b) ≠ 0 ∧
      ∀ L : ℂ, ¬ Tendsto (fun n => secondAt (F n)
        (polarizedMode k a b) (polarizedMode k a b)) atTop (𝓝 L) := by
  filter_upwards [(packet_matches c).multiplied_high hc hx hG hne] with k hk
  refine ⟨hk.1,fun a b h => ⟨(hk.2 a b h).1,?_⟩⟩
  intro L he
  have ht : Tendsto (fun j : ℕ => 2*j) atTop atTop :=
    tendsto_atTop_mono (fun j : ℕ => show j ≤ 2*j by omega) tendsto_id
  have d := ((he.comp (tendsto_add_atTop_nat 1)).sub he).comp ht
  rw [sub_self] at d
  apply (hk.2 a b h).2
  refine d.congr' (Eventually.of_forall fun j => ?_)
  simp only [Function.comp_def,polarizedMode,hF.mixed hG (polarization_sym _ _ _)
    (polarization_sym _ _ _),sum_range_succ]
  ring

#print axioms Multiplier.phase_path
#print axioms mixed
#print axioms no_limit
end Truncates
end ADM.Quantum.Response.Order.TensorSeries
