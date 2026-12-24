import TOD4_TOD5_S1_ACTUAL_THE_BUFFERED_FLAT_CORNER_SCREEN_CHOOSES_ITS_OWN_NORMALIZED_INWARD_KERNEL_R4
import TOD4_TOD5_S1_ACTUAL_A_TRUE_INWARD_KERNEL_WITH_AN_OPEN_SAMPLE_BUFFER_HAS_THE_SAME_OLD_MOLLIFIER_GERM_R2

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 2200000 in
theorem actualS1_the_true_inward_samples_stay_in_the_original_open_side_for_an_entire_neighborhood_even_at_the_edge
    (k : Ix3) (p : SpaceModel) (r R ε : ℝ) (ε0 : 0<ε)
    (room : r+2*ε*‖endUnitAxis k‖+ε<R) {x : SpaceModel}
    (X : x∈actualS1ClosedFlatVisibleScreen k p r) :
    ∀ᶠ q in 𝓝 x,∀ y : SpaceModel,‖y‖≤ε →
      actualS1InwardCenter k ε q-y∈interior (actualS1ClosedFlatVisibleScreen k p R) := by
  let B := 2*ε*‖endUnitAxis k‖+ε
  let d := min (ε/2) ((R-r-B)/2)
  have spare : 0<R-r-B := by dsimp [B]; linarith only [room]
  have d0 : 0<d := lt_min (half_pos ε0) (half_pos spare)
  have d₁ : d≤ε/2 := min_le_left _ _
  have d₂ : d≤(R-r-B)/2 := min_le_right _ _
  filter_upwards [ball_mem_nhds x d0] with q Q
  intro y Y
  let z := actualS1InwardCenter k ε q-y
  have qx : ‖q-x‖<d := by rw [←dist_eq_norm]; exact mem_ball.mp Q
  have e₀ : (endUnitAxis k) k=1 := by simp [endUnitAxis]
  have qc : ‖(q-x) k‖≤‖q-x‖ := PiLp.norm_apply_le (q-x) k
  have yc : ‖y k‖≤‖y‖ := PiLp.norm_apply_le y k
  rw [Real.norm_eq_abs] at qc yc
  change |q k-x k|≤‖q-x‖ at qc
  have L := (abs_le.mp qc).1
  have Y₁ := (le_abs_self _).trans (yc.trans Y)
  have X₀ : 0≤x k := X.2
  have z0 : 0<z k := by
    change 0<q k+(2*ε)*(endUnitAxis k) k-y k
    rw [e₀,mul_one]
    linarith only [qx,d₁,L,Y₁,ε0,X₀]
  have Z₀ : z-q=(2*ε) • endUnitAxis k-y := by
    dsimp [z,actualS1InwardCenter]
    abel
  have Z₁ : dist z q≤B := by
    rw [dist_eq_norm,Z₀]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤2*ε)]
    exact add_le_add le_rfl Y
  have zz : z∈ball p R := by
    apply mem_ball.mpr
    have E := (dist_triangle z q p).trans
      (add_le_add Z₁ ((dist_triangle q x p).trans
        (add_le_add (mem_ball.mp Q).le (mem_closedBall.mp X.1))))
    linarith only [E,d₂,spare]
  let O : Set SpaceModel := ball p R∩{w : SpaceModel|0<w k}
  have Oo : IsOpen O :=
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj k).continuous)
  have incl : O⊆actualS1ClosedFlatVisibleScreen k p R := by
    intro w W
    refine ⟨ball_subset_closedBall W.1,?_⟩
    change 0≤w k
    exact (show 0<w k from W.2).le
  exact interior_maximal incl Oo ⟨zz,z0⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_true_inward_samples_stay_in_the_original_open_side_for_an_entire_neighborhood_even_at_the_edge
