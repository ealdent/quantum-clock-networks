import SplitSpatialStrain
import SplitNormalCarrier
import SplitNormalExternal
import LatticeShearPlanar

/-! # A single bounded nonzero-state column forces a translation -/
noncomputable section
namespace ADM.SplitWick.Domain.Spatial
open TorusSpace SplitADM Grid Wave Filter Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

theorem quadratic_complete {f : R} (h : ∀ u : ℕ → R, Escapes u →
    Tendsto (fun n => avg (f * u n ^ 2)) atTop (𝓝 0)) : f = 0 := by
  apply hartley_complete
  intro k
  obtain ⟨a,b,ha,hb,hga,hgb,he⟩ := carrier_pair k
  have hm (u : ℕ → R) (hu : Escapes u) (hg : Escapes (fun n => wave k * u n)) :
      Tendsto (fun n => avg (f * wave k * u n ^ 2)) atTop (𝓝 0) := by
    have ht := ((h _ (hu.add hg)).sub (h _ (hu.sub hg))).div_const 4
    rw [sub_zero,zero_div] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    rw [div_eq_iff (by norm_num : (4:ℝ) ≠ 0)]
    simp only [Pi.add_apply,Pi.sub_apply,←map_sub]
    have e : f * (u n + wave k * u n)^2 - f * (u n - wave k * u n)^2 =
        (4:ℝ) • (f * wave k * u n ^ 2) := by
      apply eval_ext
      intro x
      simp only [map_mul,map_sub,map_add,map_pow,map_smul,smul_eq_mul]
      ring
    rw [e,map_smul,smul_eq_mul,mul_comm]
  have ht := (hm a ha hga).add (hm b hb hgb)
  rw [add_zero] at ht
  apply tendsto_nhds_unique (show Tendsto (fun _ : ℕ => avg (f * wave k)) atTop (𝓝 (avg (f * wave k))) from tendsto_const_nhds)
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  rw [←map_add,←mul_add,he,mul_one]

def Translation (X : Vec R) : Prop := ∀ i, X i = avg (X i) • (1:R)

variable {X : Vec R} {B : NormalForm} {v : States}

theorem Translation.d (h : Translation X) (i j : I) : chart.d i (X j) = 0 := by
  rw [h j,Derivation.map_smul,Derivation.map_one_eq_zero,smul_zero]

theorem rigid (h : ∀ i j, strain X i j = 0) : Translation X := by
  have div : chart.div X = 0 := by
    apply eval_ext
    intro x
    have hs (i : I) := congrArg (eval x) (h i i)
    simp only [strain,if_true,Electric.Chart.div,Fin.sum_univ_three,map_sub,map_mul,
      map_ofNat,map_add,map_zero] at hs ⊢
    linarith [hs 0,hs 1,hs 2]
  have skew (i j : I) : chart.d i (X j) = -chart.d j (X i) := by
    have hs := h i j
    simp only [strain,div,ite_self,sub_zero] at hs
    apply eval_ext
    intro x
    have he := congrArg (eval x) hs
    rw [map_mul,map_ofNat,map_add,map_zero] at he
    rw [map_neg]
    linarith
  have flat (i j k : I) : chart.d k (chart.d i (X j)) = 0 := by
    have he : chart.d k (chart.d i (X j)) = -chart.d k (chart.d i (X j)) := by
      calc
        _ = -chart.d k (chart.d j (X i)) := by rw [skew i j,map_neg]
        _ = chart.d j (chart.d i (X k)) := by rw [chart.commute k j,skew k i,map_neg,neg_neg]
        _ = -chart.d k (chart.d i (X j)) := by rw [chart.commute j i,skew j k,map_neg,chart.commute i k]
    apply eval_ext
    intro x
    have hz := congrArg (eval x) he
    rw [map_neg] at hz
    rw [map_zero]
    linarith
  intro j
  apply Quantum.LatticeShear.gradient_constant
  intro i
  rw [Quantum.LatticeShear.gradient_constant (flat i j),stokes,zero_smul]

theorem translation_of_bounded (hB : Encodes Cube.scale (shiftData X) B)
    (hv : v ≠ 0) (hb : BoundedColumn B v) : Translation X :=
  rigid fun i j => quadratic_complete fun _ hu => strain_decay hB hv hb i j hu

theorem encodes_shift (X : Vec R) :
    Encodes Cube.scale (shiftData X) (ADM.Split.W.form (shift X)) := by
  have h := ADM.Split.W.encodes (shift X)
  rw [external_eq] at h
  exact h

theorem unbounded_shift (hX : ¬Translation X) (hv : v ≠ 0) :
    ¬ BoundedColumn (ADM.Split.W.form (shift X)) v :=
  fun hb => hX (translation_of_bounded (encodes_shift X) hv hb)

#print axioms quadratic_complete
#print axioms Translation.d
#print axioms rigid
#print axioms translation_of_bounded
#print axioms encodes_shift
#print axioms unbounded_shift
end ADM.SplitWick.Domain.Spatial
