import SignalInfo.Extension.Compression
import SignalInfo.Extension.Flag

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {p : Fin n → ℝ} {m d : ℕ}

theorem incIso (h : d ≤ m) : (inc d m)ᴴ * inc d m = (1 : CMat (Fin d)) := by
  ext a b
  have e (k : Fin m) : k.val = a.val ↔ k = Fin.castLE h a :=
    ⟨fun z => Fin.ext z, fun z => congrArg Fin.val z⟩
  have f (k : Fin m) : k.val = b.val ↔ k = Fin.castLE h b :=
    ⟨fun z => Fin.ext z, fun z => congrArg Fin.val z⟩
  simp [Matrix.mul_apply,inc,e,f,one_apply,eq_comm]

theorem restrictCorner (h : d ≤ m) (X : Density) :
    corner X d = (inc d m)ᴴ * corner X m * inc d m := by
  ext a b
  have e (k : Fin m) : k.val = a.val ↔ k = Fin.castLE h a :=
    ⟨fun z => Fin.ext z, fun z => congrArg Fin.val z⟩
  have f (k : Fin m) : k.val = b.val ↔ k = Fin.castLE h b :=
    ⟨fun z => Fin.ext z, fun z => congrArg Fin.val z⟩
  simp [Matrix.mul_apply,inc,e,f,corner]

theorem cutMono (hp : ∀ i, 0 < p i) (R : Fin n → Density) (i : Fin n) :
    Monotone (fun m => cutD R hp m i) := by
  intro d m h
  apply compression ((R i).pos m) (meanPos hp R m) ((R i).pos d) (meanPos hp R d)
    (incIso h) (restrictCorner h _) _ (fun v e => kernel hp R m v e i)
    (fun v e => kernel hp R d v e i)
  simp only [mean,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
    ← restrictCorner h]

theorem cutNonneg (hp : ∀ i, 0 < p i) (R : Fin n → Density) (m : ℕ) (i : Fin n) :
    0 ≤ cutD R hp m i := by
  have z : cutD R hp 0 i = 0 := by simp [cutD,relative,vNEntropy,Matrix.trace]
  exact z.ge.trans (cutMono hp R i (Nat.zero_le m))

/-- Relative entropy against the average in the increasing finite-section
definition. For every positive prior the supremum is finite. -/
def lindblad (R : Fin n → Density) (hp : ∀ i, 0 < p i) (i : Fin n) :=
  ⨆ m, cutD R hp m i

def holevo (R : Fin n → Density) (hp : ∀ i, 0 < p i) :=
  ∑ i, p i * lindblad R hp i

variable [NeZero n]

theorem tendstoRelative (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (R : Fin n → Density) (i : Fin n) :
    Tendsto (fun m => cutD R hp m i) atTop (𝓝 (lindblad R hp i)) := by
  obtain ⟨G,_,_,_,cap⟩ := closed_bound (c := fun _ _ => 0) hp sp
    (fun _ _ => rfl) (fun _ _ _ => zero_le_one)
  apply tendsto_atTop_ciSup (cutMono hp R i)
  refine ⟨seriesEntropy G / p i,?_⟩
  rintro _ ⟨m,rfl⟩
  apply (le_div_iff₀' (hp i)).mpr
  exact (single_le_sum (f := fun j => p j * cutD R hp m j)
    (fun j _ => mul_nonneg (hp j).le (cutNonneg hp R m j)) (mem_univ i)).trans
      ((cutBound hp sp R m).trans (cap _ (flagged R m) (fun _ _ _ => root_ge _ _)))

theorem tendstoHolevo (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (R : Fin n → Density) :
    Tendsto (fun m => ∑ i, p i * cutD R hp m i) atTop (𝓝 (holevo R hp)) :=
  tendsto_finset_sum _ fun i _ => tendsto_const_nhds.mul (tendstoRelative hp sp R i)

end SignalRead.Extension
