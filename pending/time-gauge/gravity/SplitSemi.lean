import SplitSemiDecay

/-! # Simultaneous continuum and semiclassical limit of arbitrary fixed products of Lie trees -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM (Slot)
open Repeat (End Fock)
open Moment (CellPoly)
open FiniteCut MvPolynomial
open SplitWick.Wave.Cube (Frequency)
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A
variable {d : ℕ → ℝ}

variable {x : Background}

theorem Small.basic_rapid (hd : Small d) (hx : Bounded x) (w : History)
    (z : Occ) (k : ℕ) :
    Tendsto (fun j : ℕ => ((j:ℝ)+1)^k • residual d x w j (basic z)) atTop (𝓝 0) := by
  obtain ⟨m,h⟩ := hd.basic_bound hx w z
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (Semi.fast (k+m))
  filter_upwards [h] with j hj
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left hj (by positivity)

theorem Small.rapid (hd : Small d) (hx : Bounded x) (w : History)
    (v : CellPoly) (k : ℕ) :
    Tendsto (fun j : ℕ => ((j:ℝ)+1)^k • residual d x w j v) atTop (𝓝 0) := by
  induction v using MvPolynomial.induction_on' with
  | monomial z a =>
    have t := (hd.basic_rapid hx w z k).const_smul a
    rw [smul_zero] at t
    refine t.congr fun j => ?_
    rw [smul_comm a,←map_smul,basic,smul_monomial,smul_eq_mul,mul_one]
  | add v u hv hu =>
    simpa only [map_add,smul_add,add_zero] using hv.add hu

theorem Small.transfer (hd : Small d) (hx : Bounded x) (w : History)
    (v : CellPoly) {b : ℝ} (hb : Tendsto (fun j => predicted w (x j)) atTop (𝓝 b)) :
    Tendsto (fun j => Finite.embed (raw w (d j) (x j) v)) atTop (𝓝 ((b:ℂ) • Finite.embed v)) := by
  have he := hd.rapid hx w v 0
  simp only [pow_zero,one_smul,residual,LinearMap.sub_apply,LinearMap.comp_apply,
    LinearMap.smul_apply] at he
  simpa only [sub_add_cancel,zero_add] using he.add (hb.ofReal.smul_const (Finite.embed v))

abbrev Data := Slot × Bool → R

def sampled (q : Data) : Background := fun j => restrict (W.index j) q

def classical (w : History) (q : Data) : ℝ := (w.map fun t => t.continuum q).prod

theorem classical_limit (w : History) (q : Data) :
    Tendsto (fun j => predicted w (sampled q j)) atTop (𝓝 (classical w q)) := by
  induction w with
  | nil => exact tendsto_const_nhds
  | cons t w ih =>
    simpa only [predicted,classical,List.map_cons,List.prod_cons,sampled,
      Function.comp_apply] using ((t.limit q).comp W.index_top).mul ih

/-- The same radius works for all smooth data, every fixed finite product of
nested brackets, and every fixed polynomial input. -/
theorem Small.continuum (hd : Small d) (w : History) (q : Data) (v : CellPoly) :
    Tendsto (fun j => Finite.embed (raw w (d j) (sampled q j) v)) atTop
      (𝓝 ((classical w q:ℂ) • Finite.embed v)) :=
  hd.transfer (x:=sampled q) (restrict_bound q) w v (classical_limit w q)

theorem universal :
    ∃ δ : ℕ → ℝ, (∀ j, 0 < δ j) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ d : ℕ → ℝ, (∀ᶠ j in atTop, 0 < d j ∧ d j ≤ δ j) →
        ∀ (w : History) (q : Data) (v : CellPoly),
          Tendsto (fun j => Finite.embed (raw w (d j) (sampled q j) v)) atTop
            (𝓝 ((classical w q:ℂ) • Finite.embed v)) :=
  ⟨radius,radius_pos,radius_small.zero,fun _ h => Small.continuum h⟩

#print axioms Small.basic_rapid
#print axioms Small.rapid
#print axioms Small.transfer
#print axioms classical_limit
#print axioms Small.continuum
#print axioms universal

end ADM.Split.Semi
