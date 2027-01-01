import SplitSpatialObstruction

/-! # The transport matrix of a torus translation has finite columns -/
noncomputable section
namespace ADM.SplitWick.Domain.Spatial
open TorusSpace SplitADM Grid Wave Filter Topology
open Wave.Cube (Frequency cas)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

/-- Changing the sign in one signed Hartley factor. -/
def flip (k : Frequency) (i : I) : Frequency :=
  fun j => if i = j then -k j else k j

theorem flip_self (k : Frequency) (i : I) : flip (flip k i) i = k := by
  funext j
  by_cases h : i = j <;> simp [flip,h]

theorem d_wave (k : Frequency) (i : I) :
    chart.d i (wave k) = (k i : ℝ) • wave (flip k i) := by
  apply eval_ext
  intro x
  have ht := hasDerivAt_axis i (wave k) x 0
  rw [zero_smul,add_zero] at ht
  let C := ∏ j ∈ Finset.univ.erase i, cas (k j * x j)
  have split (t : ℝ) :
      eval (x + t • axis i) (wave k) = cas (k i * (x i + t)) * C := by
    rw [wave_eval,Cube.wave,←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [axis]
    apply Finset.prod_congr rfl
    intro j hj
    simp [axis,(Finset.mem_erase.mp hj).1.symm]
  have hd : HasDerivAt (fun t : ℝ => k i * (x i + t)) (k i : ℝ) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_add (x i)).const_mul (k i:ℝ))
  simp only [split,cas] at ht
  have he := ht.unique ((hd.cos.add hd.sin).mul_const C)
  rw [he,map_smul,smul_eq_mul,wave_eval,Cube.wave,←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hr : (∏ j ∈ Finset.univ.erase i, cas (flip k i j * x j)) = C := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [flip,if_neg (Finset.mem_erase.mp hj).1.symm]
  rw [hr,flip,if_pos rfl,Int.cast_neg,neg_mul (k i:ℝ) (x i),cas,Real.cos_neg,Real.sin_neg]
  ring

theorem wave_orth (k l : Frequency) :
    avg (wave k * wave l) = if k = l then 1 else 0 := by
  apply tendsto_nhds_unique (SplitLimit.Joint.const (wave k * wave l)).mean_limit
  refine tendsto_const_nhds.congr' ?_
  have ht : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  filter_upwards [Cube.eventually_modes (fun n => n+1) ht {k,l}] with n hn
  have hk : k ∈ Cube.modes (n+1) := hn (by simp)
  have hl : l ∈ Cube.modes (n+1) := hn (by simp)
  simp only [SplitLimit.mean_eq,SplitLimit.sample,map_mul,wave_eval,ADM.Split.W.point_eq,
    Cube.dual k l hk hl]
  split
  · exact (inv_mul_cancel₀ (SplitLimit.count_pos n).ne').symm
  rw [mul_zero]

/-- Symmetric projection of one raw tensor mode. -/
def atom (a : Mode) : Tensor R := polarized (unitA a.2.1 a.2.2) (wave a.1)

def symEntry (s : Slot) (i j : I) : ℝ :=
  1/2 * (unitA s.1 s.2 (i,j) + unitA s.1 s.2 (j,i))

theorem atom_entry (a : Mode) (i j : I) :
    atom a i j = symEntry a.2 i j • wave a.1 := by
  rw [atom,polarized,project_at,←add_smul,symEntry,←smul_smul,half,←Algebra.smul_def]

def transport (X : Vec R) (a b : Mode) : ℝ :=
  avg (pair (atom a) (lie chart X (atom b)))

variable {X : Vec R}

theorem Translation.lie_flow (h : Translation X) (q : Tensor R) :
    lie chart X q = flow chart X q := by
  funext i j
  simp only [lie,flow,Electric.Chart.dir,h.d,mul_zero,add_zero]

theorem Translation.skew (h : Translation X) (a b : Mode) :
    transport X a b = -transport X b a := by
  have hr (q : Tensor R) : momentumRate chart X q = flow chart X q := by
    funext i j
    simp [momentumRate,up,Electric.Chart.div,jac,act,transpose,h.d]
  apply eq_neg_of_add_eq_zero_left
  rw [transport,transport,pair_comm (atom b),←map_add,h.lie_flow (atom a),←hr]
  rw [add_comm,momentum_lie]
  exact each_density chart X Torus.cell _

theorem Translation.entry (h : Translation X) (a b : Mode) :
    transport X a b = ∑ i, avg (X i) * (symEntry b.2 a.2.1 a.2.2 * b.1 i) *
      (if a.1 = flip b.1 i then 1 else 0) := by
  have hs : Sym (lie chart X (atom b)) := lie_sym chart X _ (project_sym _)
  rw [transport,atom,polarized_unit _ _ _ hs,h.lie_flow,flow,atom_entry,Electric.Chart.dir,
    Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i,Derivation.map_smul,d_wave,smul_mul_assoc,one_mul,mul_smul_comm,mul_smul_comm,
    mul_smul_comm,map_smul,map_smul,map_smul,wave_orth]
  simp only [smul_eq_mul,map_smul,avg_one,mul_one]
  ring

theorem Translation.sparse (h : Translation X) {a b : Mode}
    (hout : ∀ i, a.1 ≠ flip b.1 i) : transport X a b = 0 := by
  simp [h.entry,hout]

#print axioms flip_self
#print axioms d_wave
#print axioms wave_orth
#print axioms atom_entry
#print axioms Translation.lie_flow
#print axioms Translation.skew
#print axioms Translation.entry
#print axioms Translation.sparse
end ADM.SplitWick.Domain.Spatial
