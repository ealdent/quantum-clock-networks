import LatticeLiftTaylor

/-! # Division by the perturbation parameter with a regular quotient

The closure statement is about functions on a genuine neighbourhood.
The quotient has a well-defined, finite Fourier value at the origin. -/
noncomputable section
namespace ADM.Quantum.LatticeLift
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000

structure Splits (h : Tensor R) (F : ℝ → R) : Prop where
  reg : Taylor h F
  tail : ∃ G, Taylor h G ∧ ∀ᶠ t in 𝓝 (0:ℝ), F t = F 0 + t • G t

variable {h : Tensor R} {F G : ℝ → R}

theorem Splits.fixed {a : R} (ha : Trig a) : Splits h (fun _ => a) :=
  ⟨.fixed ha,fun _ => 0,.fixed .zero,Eventually.of_forall (fun _ => by simp)⟩

theorem Splits.param : Splits h (fun t => t • (1:R)) :=
  ⟨.param,fun _ => 1,.fixed .one,Eventually.of_forall (fun _ => by simp)⟩

theorem Splits.congr (hf : Splits h F) (e : F =ᶠ[𝓝 0] G) : Splits h G := by
  obtain ⟨A,ha,he⟩ := hf.tail
  refine ⟨hf.reg.congr e,A,ha,?_⟩
  filter_upwards [e,he] with t ht hA
  rw [← ht,← e.self_of_nhds,hA]

theorem Splits.add (hf : Splits h F) (hg : Splits h G) : Splits h (fun t => F t + G t) := by
  obtain ⟨A,ha,he⟩ := hf.tail
  obtain ⟨B,hb,hd⟩ := hg.tail
  refine ⟨hf.reg.add hg.reg,_,ha.add hb,?_⟩
  filter_upwards [he,hd] with t ht hs
  rw [ht,hs,smul_add]
  abel

theorem Splits.sub (hf : Splits h F) (hg : Splits h G) : Splits h (fun t => F t - G t) := by
  obtain ⟨A,ha,he⟩ := hf.tail
  obtain ⟨B,hb,hd⟩ := hg.tail
  refine ⟨hf.reg.sub hg.reg,_,ha.sub hb,?_⟩
  filter_upwards [he,hd] with t ht hs
  rw [ht,hs,smul_sub]
  abel

theorem Splits.mul (hf : Splits h F) (hg : Splits h G) : Splits h (fun t => F t * G t) := by
  obtain ⟨A,ha,he⟩ := hf.tail
  obtain ⟨B,hb,hd⟩ := hg.tail
  refine ⟨hf.reg.mul hg.reg,_,(ha.mul hg.reg).add ((Taylor.fixed hf.reg.trig).mul hb),?_⟩
  filter_upwards [he,hd] with t ht hs
  rw [ht,hs,add_mul,mul_add,smul_add,smul_mul_assoc,mul_smul_comm]
  abel

theorem path_entry (hh : Transverse h) (i j : I) :
    Splits h (fun t => (g (path h t)).q i j) := by
  refine ((Splits.fixed (delta_poly i j)).add (Splits.param.mul
    (.fixed (hh.trig i j)))).congr ?_
  filter_upwards [path_q hh.sym] with t ht
  simp only [ht,Pi.add_apply,Pi.smul_apply,smul_mul_assoc,one_mul]

theorem path_det (hh : Transverse h) : Splits h (fun t => det (g (path h t)).q) := by
  let E := path_entry hh
  exact (((E 0 0).mul (((E 1 1).mul (E 2 2)).sub ((E 1 2).mul (E 2 1)))).sub
    ((E 0 1).mul (((E 1 0).mul (E 2 2)).sub ((E 1 2).mul (E 2 0))))).add
    ((E 0 2).mul (((E 1 0).mul (E 2 1)).sub ((E 1 1).mul (E 2 0))))

theorem path_vol (hh : Transverse h) : Splits h (vol h) := by
  obtain ⟨G,hg,he⟩ := (path_det hh).tail
  refine ⟨.volume,_,hg.mul .auxiliary,?_⟩
  filter_upwards [he] with t ht
  have e (s : ℝ) : det (g (path h s)).q = vol h s * vol h s := (g_square _).symm
  rw [e,e,vol_base,one_mul] at ht
  rw [vol_base,← smul_mul_assoc,← sub_eq_iff_eq_add'.mpr ht]
  calc
    _ = 1 + (vol h t - 1) * ((1 + vol h t) * aux h t) := by rw [vol_aux,mul_one]; ring
    _ = _ := by ring

theorem inverse_split (hf : Splits h F) (hg : Taylor h G)
    (e : ∀ t, F t * G t = 1) : Splits h G := by
  obtain ⟨A,ha,he⟩ := hf.tail
  refine ⟨hg,_,((ha.mul hg).mul (.fixed hg.trig)).neg,?_⟩
  filter_upwards [he] with t ht
  rw [smul_neg,← smul_mul_assoc,← smul_mul_assoc,← sub_eq_iff_eq_add'.mpr ht]
  calc
    _ = G 0 + -(G 0 * (F t * G t) - G t * (F 0 * G 0)) := by rw [e,e]; ring
    _ = _ := by ring

theorem Taylor.split (hf : Taylor h F) (hh : Transverse h) : Splits h F := by
  induction hf with
  | fixed ha => exact .fixed ha
  | param => exact .param
  | volume => exact path_vol hh
  | inverse => exact inverse_split (path_vol hh) .inverse (vol_inv h)
  | auxiliary => exact inverse_split ((Splits.fixed .one).add (path_vol hh)) .auxiliary (vol_aux h)
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg
  | congr _ he hi => exact hi.congr he

theorem Taylor.peel (hf : Taylor h F) (hh : Transverse h) (hz : F 0 = 0) :
    ∃ G, Taylor h G ∧ ∀ᶠ t in 𝓝 (0:ℝ), F t = t • G t := by
  simpa only [hz,zero_add] using (hf.split hh).tail

theorem Taylor.variation (hf : Taylor h F) (hG : ∀ᶠ t in 𝓝 (0:ℝ), G t = G 0 + t • F t) :
    Variation G (F 0) := by
  intro x
  refine (hf.joint x).congr ?_
  filter_upwards [continuousAt_fst.tendsto.eventually hG] with y hy
  by_cases e : y.1 = 0
  · rw [e,secant_zero]
  rw [secant,if_neg e,hy,add_sub_cancel_left,inv_smul_smul₀ e]

theorem Taylor.peel_twice (hf : Taylor h F) (hh : Transverse h)
    (hz : F 0 = 0) (hd : Variation F 0) :
    ∃ G, Taylor h G ∧ ∀ᶠ t in 𝓝 (0:ℝ), F t = t^2 • G t := by
  obtain ⟨A,ha,he⟩ := hf.peel hh hz
  have hv := ha.variation (G := F) (by simpa only [hz,zero_add] using he)
  have hA : A 0 = 0 := eval_ext (fun x => (hv.pointwise x).unique (hd.pointwise x))
  obtain ⟨B,hb,hb'⟩ := ha.peel hh hA
  refine ⟨B,hb,?_⟩
  filter_upwards [he,hb'] with t h₁ h₂
  rw [h₁,h₂,smul_smul,sq]

#print axioms Taylor.peel
#print axioms Taylor.peel_twice
end ADM.Quantum.LatticeLift
