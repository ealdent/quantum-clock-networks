import JetWardLimitChain

/-! # A root collar for a nested Lie word of any finite depth

At a fixed depth only disjoint matrix limits with exactly twice that
many outside letters enter. The widths of the intermediate collars may
depend on the depth, since the regulator limit is taken first.
-/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {A : Scheme E} {d l : ℕ}

theorem normal_sub (A : Scheme E) (f g : R) :
    normal A (f-g) = normal A f - normal A g := by
  funext n
  exact map_sub (A n).H f g

private theorem bridge_identity (A : Scheme E) (f g : R) (P Q W : OpNet E) :
    comm (normal A f) P - comm (normal A g) Q =
      (comm (normal A f) (P-W) - comm (normal A g) (Q-W)) -
      comm W (normal A (f-g)) := by
  rw [normal_sub]
  simp only [comm,sub_mul,mul_sub]
  abel

theorem DisjointDepth.trim (hd : DisjointDepth A d) {u z : R}
    (hz : ∀ x : Point, eval x z ≠ 0 → |eval x u| ≤ 1) (xs : List R)
    (hlen : l+xs.length=d+1) (p : R) {r : ℝ}
    (hr : 1 < r) (hp : ∀ x : Point, |eval x u| ≤ r → eval x p = 1) :
    Silent A l (d/2+1) (chain A xs z - chain A (xs.map (fun f => p*f)) z) := by
  induction xs using WellFounded.induction (measure (@List.length R)).wf generalizing l p r with
  | h xs ih =>
    cases xs with
    | nil => simp only [List.map_nil,sub_self]; exact silent_zero A l _
    | cons f xs =>
      rw [List.length_cons] at hlen
      obtain ⟨r₁,h₁,h₁'⟩ := exists_between hr
      obtain ⟨r₂,h₂,h₂'⟩ := exists_between h₁'
      have hpos : 0 < r₁ := zero_lt_one.trans h₁
      let m := band u r₁ r₂
      have hi (x : Point) (hx : |eval x u| ≤ r₁) : eval x m = 1 := band_on u hpos h₂ x hx
      have ho (x : Point) (hx : eval x m ≠ 0) : |eval x u| ≤ r₂ :=
        le_of_not_gt fun ht => hx (band_off u hpos h₂ x ht)
      have hm : m * p = m := by
        apply eval_ext
        intro x
        rw [map_mul]
        by_cases h : eval x m = 0
        · rw [h,zero_mul]
        rw [hp x ((ho x h).trans h₂'.le),mul_one]
      have hh (x : Point) (hx : eval x (f-p*f) ≠ 0) : r ≤ |eval x u| := by
        by_contra! hn
        rw [map_sub,map_mul,hp x hn.le,one_mul,sub_self] at hx
        exact hx rfl
      have hz' : Apart z (f-p*f) := ⟨u,1,r,hr,hz,hh⟩
      have ht : ∀ w ∈ xs.map (fun g => m*g), Apart w (f-p*f) := by
        intro w hw
        obtain ⟨g,_,rfl⟩ := List.mem_map.mp hw
        refine ⟨u,r₂,r,h₂',fun x hx => ho x ?_,hh⟩
        rw [map_mul] at hx
        exact left_ne_zero_of_mul hx
      have hL := ih xs (by change _ < List.length (f::xs); simp) (l:=l+1) (by omega) m h₁ hi
      have hQ : Silent A (l+1) (d/2+1)
          (chain A (xs.map (fun g => p*g)) z - chain A (xs.map (fun g => m*g)) z) := by
        have eq : (xs.map (fun g => p*g)).map (fun g => m*g) = xs.map (fun g => m*g) := by
          rw [List.map_map]
          simp only [Function.comp_def,← mul_assoc,hm]
        rw [← eq]
        exact ih (xs.map fun g => p*g)
          (by change List.length (xs.map _) < List.length (f::xs); simp)
          (l:=l+1) (by rw [List.length_map]; omega) m h₁ hi
      rw [List.map_cons,chain_cons,chain_cons,bridge_identity A _ _
        _ _ (chain A (xs.map (fun g => m*g)) z)]
      exact ((hL.comm (deg_normal A f) rfl).sub (hQ.comm (deg_normal A (p*f)) rfl)).sub
        (hd.outside _ hz' ht (by rw [List.length_map]; omega))

theorem DisjointDepth.neighborhood {xs : List R}
    (hd : DisjointDepth A (2*xs.length)) (u z : R) :
    Fades (fun n =>
      state A (chain A xs (Pulse.mark.pull u*z)) n -
      state A (chain A (xs.map (fun f => Pulse.wide.pull u*f)) (Pulse.mark.pull u*z)) n) := by
  have hz (x : Point) (hx : eval x (Pulse.mark.pull u*z) ≠ 0) : |eval x u| ≤ 1 := by
    rw [map_mul,Pulse.eval_pull] at hx
    exact Pulse.mark_on (left_ne_zero_of_mul hx)
  have h := hd.trim hz xs (l:=xs.length+1) (by omega) (Pulse.wide.pull u)
    (by norm_num : (1:ℝ) < 5/2) (fun x hx => Pulse.wide_full hx)
  rw [show (2*xs.length)/2+1 = xs.length+1 by omega] at h
  exact h.fades ((chain_degree A xs _).sub (by
    simpa only [List.length_map] using
      chain_degree A (xs.map (fun f => Pulse.wide.pull u*f)) (Pulse.mark.pull u*z)))

#print axioms DisjointDepth.trim
#print axioms DisjointDepth.neighborhood
end ADM.Quantum.JetWard.Regulated
