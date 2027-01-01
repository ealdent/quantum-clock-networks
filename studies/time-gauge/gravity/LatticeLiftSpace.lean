import LatticeLiftTrig
import LatticeTTGauge

/-! # The TT subspace and the orthogonal correction space -/
noncomputable section
namespace ADM.Quantum.LatticeLift
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000
open LatticeCharge (Site Data synth sectionField)

def packT : Tensor R →ₗ[ℝ] Fields J where
  toFun A := pack (A,0)
  map_add' A B := by funext j; rcases j with _ | j <;> simp [pack]
  map_smul' c A := by funext j; rcases j with _ | j <;> simp [pack]

theorem packT_tensor (p : Lattice) (A : Tensor ℝ) (r : ℝ) :
    packT (tensor p A r) = mode p A r := rfl

theorem field_pair (A B : Tensor R) : pairing (packT A) (packT B) = avg (pair A B) := by
  change pairing (pack (A,0)) (pack (B,0)) = _
  rw [pairing_pack,Symbol.test,Symbol.contract,zero_mul,add_zero]
  rfl

theorem pair_rate (A B : Tensor R) (a : ℝ) : pair A (a • B) = a • pair A B := by
  simp only [pair,Pi.smul_apply,mul_smul_comm,Finset.smul_sum]

theorem rate_pair (A B : Tensor R) (a : ℝ) : pair (a • A) B = a • pair A B := by
  rw [pair_comm,pair_rate,pair_comm]

theorem sym_plus {A B : Tensor R} (h : Sym A) (k : Sym B) : Sym (A+B) :=
  fun i j => congrArg₂ (·+·) (h i j) (k i j)

theorem sym_scale {A : Tensor R} (h : Sym A) (c : ℝ) : Sym (c • A) :=
  fun i j => congrArg (c • ·) (h i j)

theorem div_add (A B : Tensor R) : divT chart (A+B) = divT chart A + divT chart B := by
  funext i
  simp [divT,Finset.sum_add_distrib]

theorem div_scale (a : ℝ) (A : Tensor R) : divT chart (a • A) = a • divT chart A := by
  funext i
  simp only [divT,Pi.smul_apply,Derivation.map_smul,Finset.smul_sum]

structure Transverse (A : Tensor R) : Prop where
  sym : Sym A
  trace : pair delta A = 0
  div : divT chart A = 0
  trig : Fourier A

structure Correction (A : Tensor R) : Prop where
  sym : Sym A
  trig : Fourier A
  orth : ∀ ⦃p : Lattice⦄ ⦃B : Tensor ℝ⦄, p ≠ 0 → TT p B → ∀ r,
    pairing (mode p B r) (packT A) = 0

variable {A B : Tensor R}

theorem Transverse.zero : Transverse 0 :=
  ⟨fun _ _ => rfl,pair_zero _,by funext i; simp [divT],Fourier.zero⟩

theorem Transverse.add (h : Transverse A) (k : Transverse B) : Transverse (A+B) :=
  ⟨sym_plus h.sym k.sym,by rw [pair_add,h.trace,k.trace,add_zero],
    by rw [div_add,h.div,k.div,add_zero],h.trig.add k.trig⟩

theorem Transverse.scale (h : Transverse A) (a : ℝ) : Transverse (a • A) :=
  ⟨sym_scale h.sym a,by rw [pair_rate,h.trace,smul_zero],
    by rw [div_scale,h.div,smul_zero],h.trig.scale a⟩

theorem Correction.zero : Correction 0 :=
  ⟨fun _ _ => rfl,Fourier.zero,by intros; rw [map_zero,map_zero]⟩

theorem Correction.add (h : Correction A) (k : Correction B) : Correction (A+B) :=
  ⟨sym_plus h.sym k.sym,h.trig.add k.trig,fun _ _ hp hB r => by
    rw [map_add,map_add,h.orth hp hB,k.orth hp hB,add_zero]⟩

theorem Correction.scale (h : Correction A) (a : ℝ) : Correction (a • A) :=
  ⟨sym_scale h.sym a,h.trig.scale a,fun _ _ hp hB r => by
    rw [map_smul,map_smul,h.orth hp hB,smul_zero]⟩

theorem Correction.removed (p : Lattice) (u : Vec ℝ) (a r : ℝ) :
    Correction (tensor p (LatticeTT.removed p u a) r) := by
  refine ⟨LatticeTT.tensor_sym _ (LatticeTT.removed_sym _ _ _) _,tensor_poly _ _ _,?_⟩
  intro q B hq hb s
  rw [packT_tensor,LatticeTT.removed_mode,map_add,LatticeTT.shift_zero hq hb,
    LatticeTT.trace_zero hb,zero_add]

def metricField (S : Finset Site) (x : Data) : Tensor R := (unpack (synth S x)).1

theorem synth_tensor (S : Finset Site) (x : Data) :
    Transverse (metricField S x) ∧ packT (metricField S x) = synth S x := by
  let T := fun i : TensorForm.Index =>
    tensor i.1.val (LatticeTT.pol i.1.val i.2.1) (TensorForm.shift i.2.2)
  have ht (i : TensorForm.Index) : Transverse (T i) := by
    have h := LatticeTT.pol_tt (TensorForm.forward_ne i.1.property) i.2.1
    exact ⟨LatticeTT.tensor_sym _ h.1 _,LatticeTT.tensor_trace h _,
      LatticeTT.tensor_div h _,tensor_poly _ _ _⟩
  have e : ∃ M, Transverse M ∧ packT M = synth S x := by
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨0,Transverse.zero,by simp [synth]⟩
    | @insert i S hi ih =>
      obtain ⟨M,hm,he⟩ := ih
      let a := LatticeCharge.idx i 0
      let b := LatticeCharge.idx i 1
      refine ⟨_,(((ht a).scale (x a)).add ((ht b).scale (x b))).add hm,?_⟩
      rw [map_add,map_add,map_smul,map_smul,he,synth,synth,Finset.sum_insert hi]
      rfl
  obtain ⟨M,hm,he⟩ := e
  have eq : metricField S x = M := by rw [metricField,← he]; rfl
  rw [eq]
  exact ⟨hm,he⟩

theorem metric_tt (S : Finset Site) (x : Data) : Transverse (metricField S x) :=
  (synth_tensor S x).1

theorem metric_pack (S : Finset Site) (x : Data) : packT (metricField S x) = synth S x :=
  (synth_tensor S x).2

#print axioms Correction.removed
#print axioms synth_tensor
end ADM.Quantum.LatticeLift
