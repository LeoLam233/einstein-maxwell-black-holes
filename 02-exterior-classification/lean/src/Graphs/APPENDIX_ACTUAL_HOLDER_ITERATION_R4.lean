import TOD4_GRAPH_APPENDIX_ACTUAL_OSCILLATION_LADDER_R4

/-! Iterate the actual ball oscillation step on a common center.
Use a strictly smaller closed child ball after the open-ball lower
bound, so cut test boundaries introduce no trace assumptions. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology
noncomputable section

theorem actualGraph_oscillation_nested_intervals_uniform_holder
    (R l S η : ℝ) (hR : 0<R) (hl : l≤S) (hη : 0<η) (hη₁ : η≤1) :
    ∃ α C : ℝ,0<α ∧ α<1 ∧ 0≤C ∧ ∀ (u : SpaceModel→ℝ) (x : SpaceModel),
    (∀ y∈closedBall x R,u y∈Icc l S) →
    (∀ r,0<r → r≤R → ∀ a b,a≤b →
      (∀ y∈closedBall x r,u y∈Icc a b) →
      ∃ L U : ℝ,a≤L ∧ U≤b ∧ L≤U ∧
        U-L≤(1-η/2)*(b-a)+r ∧ ∀ y∈ball x (r/16),u y∈Icc L U) →
    ∀ y∈ball x R,|u y-u x|≤C*‖y-x‖^α := by
  classical
  let β : ℝ := 1/32
  let θ : ℝ := 1-η/2
  have hb : 0<β := by norm_num [β]
  have hbθ : β<θ := by dsimp only [β,θ]; linarith only [hη₁]
  have hθ : θ<1 := by dsimp only [θ]; linarith only [hη]
  obtain ⟨α,hα,hα₁,hExp⟩ := actualGraph_geometric_decay_exponent hb hbθ hθ
  let B := S-l+R/(θ-β)
  let C := B*((β*R)^α)⁻¹
  have hB : 0≤B := add_nonneg (sub_nonneg.mpr hl) (div_nonneg hR.le (sub_pos.mpr hbθ).le)
  have hC : 0≤C := mul_nonneg hB (inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _))
  refine ⟨α,C,hα,hα₁,hC,?_⟩
  intro u x start step
  let rad := fun n : ℕ=>R*β^n
  have hr (n : ℕ) : 0<rad n := mul_pos hR (pow_pos hb _)
  have hrr (n : ℕ) : rad n≤R := by
    have h₁ : β≤1 := by norm_num [β]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hb.le h₁) hR.le).trans_eq (mul_one _)
  have child (n : ℕ) : rad (n+1)<rad n/16 := by
    dsimp only [rad]
    rw [pow_succ,←mul_assoc]
    have h := hr n
    change 0<R*β^n at h
    dsimp only [β] at *
    linarith only [h]
  let Box (n : ℕ) := {A : ℝ×ℝ // A.1≤A.2 ∧ ∀ y∈closedBall x (rad n),u y∈Icc A.1 A.2}
  let base : Box 0 := ⟨(l,S),hl,by simpa [rad] using start⟩
  have next (n : ℕ) (B : Box n) :
      ∃ D : Box (n+1), D.val.2-D.val.1≤θ*(B.val.2-B.val.1)+rad n := by
    obtain ⟨L,U,_,_,hLU,hW,hField⟩ :=
      step (rad n) (hr n) (hrr n) B.val.1 B.val.2 B.property.1 B.property.2
    exact ⟨⟨(L,U),hLU,fun y hy=>hField y (closedBall_subset_ball (child n) hy)⟩,hW⟩
  let chain : ∀ n,Box n := Nat.rec base (fun n B=>Classical.choose (next n B))
  let W := fun n=>(chain n).val.2-(chain n).val.1
  have rate (n : ℕ) : W n≤θ^n*(S-l+R/(θ-β)) := by
    have V := actualGraph_oscillation_ladder_paid W R β θ hR.le hb.le hbθ
      (fun n=>Classical.choose_spec (next n (chain n))) n
    have h0 : W 0=S-l := rfl
    rw [h0] at V
    exact V
  intro y hy
  by_cases hxy : y=x
  · simp [hxy,Real.zero_rpow hα.ne']
  let d := ‖y-x‖
  have hd : 0<d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hyR : d<R := by simpa only [mem_ball,dist_eq_norm] using hy
  have vanish : Tendsto rad atTop (𝓝 0) := by
    have a := tendsto_pow_atTop_nhds_zero_of_lt_one hb.le (show β<1 by norm_num [β])
    have H : Tendsto (fun _ : ℕ=>R) atTop (𝓝 R) := tendsto_const_nhds
    simpa only [rad,mul_zero] using H.mul a
  have ex : ∃ n,rad n≤d := (vanish.eventually (Iio_mem_nhds hd)).exists.imp (fun _ h=>h.le)
  let n := Nat.find ex
  have hnd : rad n≤d := Nat.find_spec ex
  have n₀ : n≠0 := by
    intro E
    rw [show rad n=R by simp [rad,E]] at hnd
    exact hyR.not_ge hnd
  let j := n-1
  have hj : j+1=n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr n₀)
  have hj₁ : j<n := Nat.sub_lt (Nat.pos_of_ne_zero n₀) zero_lt_one
  have hdj : d<rad j := lt_of_not_ge (Nat.find_min ex hj₁)
  have hxj : x∈closedBall x (rad j) := mem_closedBall_self (hr j).le
  have hyj : y∈closedBall x (rad j) := by
    rw [mem_closedBall,dist_eq_norm]
    exact hdj.le
  have Y := (chain j).property.2 y hyj
  have X := (chain j).property.2 x hxj
  have hWidth : |u y-u x|≤W j := abs_le.mpr ⟨by dsimp only [W]; linarith only [Y.1,X.2],
    by dsimp only [W]; linarith only [Y.2,X.1]⟩
  have geom : β^(j+1)*R≤d := by rw [hj,mul_comm]; exact hnd
  refine hWidth.trans ((rate j).trans ?_)
  have H := actualGraph_translate_ladder_to_holder hb hα hR hB hExp j geom
  change θ^j*B≤C*d^α
  rw [mul_comm (θ^j)]
  refine H.trans_eq ?_
  rw [Real.div_rpow hd.le (by positivity)]
  unfold C
  rw [div_eq_mul_inv]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_oscillation_nested_intervals_uniform_holder
