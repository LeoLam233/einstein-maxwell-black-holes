import TOD4_GRAPH_APPENDIX_ACTUAL_PRODUCE_SIGNED_GAP_VALUE
import TOD4_GRAPH_APPENDIX_ACTUAL_LOCAL_LINEAR_DATA
import TOD4_GRAPH_APPENDIX_ACTUAL_H1_PULLBACK_R2
/-! Actual linear quotient data pay a common H¹ estimate on a
fixed smaller original ball, before any limit of the quotient.
One of the two actual signed gaps suffices for this estimate. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

theorem actualGraph_uniform_local_linear_H1
    (ell0 B L r : ℝ) (hell0 : 0<ell0) (hB : 0≤B) (hL : 0≤L) (hr : 0<r) (hr₁ : r≤1) :
    ∃ E≥0,∀ (w : SpaceModel→ℝ) (M : NNReal) (z : SpaceModel) (U : Set SpaceModel),
    LipschitzWith M w → (∀ x,|w x|≤L) → closedBall z r⊆U →
    ActualGraphLocalLinearWeakData w U ell0 B →
      (∫ x in ball z (r*((1/4:ℝ)/2)),‖fderiv ℝ w x‖^2)≤E := by
  let h : ℝ := 1/4
  have hh : 0<h := by norm_num [h]
  obtain ⟨E,hE,pay⟩ := actualGraph_local_gap_gradient_uniform hh hell0 hB hB hB hB
  refine ⟨r*((2*L+r+1)^2*E),by positivity,?_⟩
  intro w M z U hw hval inside P
  have whole (a : SpaceModel) (_ha : a∈closedBall z (r*1)) : w a∈Icc (-L) L :=
    abs_le.mp (hval a)
  obtain ⟨W,K,hK,hRng,_,hD⟩ :=
    actualGraph_one_actual_bounded_scaled_quotient w hw z r (2*h) 1 (-L) L
      hr (by norm_num [h]) (by linarith only [hL]) whole
  let v := fun y=>W y+(L+r)
  let V := 2*L+r
  have lip : LipschitzWith K v := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [v,Real.dist_eq,add_sub_add_right_eq_sub] using hK.dist_le_mul x y
  have rng (y : SpaceModel) : v y∈Icc r V := by
    change r≤W y+(L+r) ∧ W y+(L+r)≤2*L+r
    exact ⟨by linarith only [(hRng y).1],by linarith only [(hRng y).2]⟩
  have all : ∀ᵐ y ∂(volume : Measure SpaceModel),y∈closedBall (0:SpaceModel) (2*h) →
      ∀ a : SpaceModel,fderiv ℝ v y a=r*fderiv ℝ w (actualGraphDilate z r y) a := by
    filter_upwards [hD] with y hy q a
    unfold v
    rw [fderiv_add_const,hy q]
  have grad : ∀ᵐ y ∂(volume : Measure SpaceModel),y∈closedBall (0:SpaceModel) (2*h) →
      ∀ i : Ix3,fderiv ℝ v y (horizonWrittenBasis i)=1*r*fderiv ℝ w
        (actualGraphDilate z r y) (horizonWrittenBasis i) :=
    all.mono (fun _ e hy i=>by simpa only [one_mul] using e hy (horizonWrittenBasis i))
  have W' : closedBall z (r*(2*h))⊆U := by
    apply (closedBall_subset_closedBall _).trans inside
    have H : 2*h≤1 := by norm_num [h]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left H hr.le
  have dom (y : SpaceModel) (hy : y∈closedBall (0:SpaceModel) (2*h)) :
      actualGraphDilate z r y∈U := by
    apply W'
    have H : ‖y‖≤2*h := by simpa only [mem_closedBall,dist_zero_right] using hy
    rw [mem_closedBall,dist_eq_norm,actualGraphDilate,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left H hr.le
  have ba := actualGraph_dilation_ae z hr _ P.coefficients
  have qb : ∀ᵐ y ∂ActualGraphOscMeasure h,
      (∀ i j,|P.A (actualGraphDilate z r y) i j|≤B) ∧
      (∀ i,|P.P (actualGraphDilate z r y) i|≤B) ∧
      (∀ i,|P.c (actualGraphDilate z r y) i|≤B) ∧ |P.Q (actualGraphDilate z r y)|≤B ∧
      ∀ a : SpaceModel,ell0*‖a‖^2≤∑ i : Ix3,(∑ j : Ix3,P.A (actualGraphDilate z r y) i j*a j)*a i := by
    filter_upwards [ae_restrict_of_ae ba,ae_restrict_mem measurableSet_closedBall] with y hy hm
    exact hy (dom y hm)
  obtain ⟨A,hAV⟩ := actualGraph_rescaled_gap_with_same_volume_bound P.A P.P P.c P.Q w v z r h 1
    ell0 B B B B hr hr₁ (by norm_num) hB K V lip rng P.mA P.mP P.mc P.mQ grad
    (fun φ M hφ hS=>P.weak φ M hφ (hS.trans W'))
    (qb.mono (fun _ e=>e.1)) (qb.mono (fun _ e=>e.2.1)) (qb.mono (fun _ e=>e.2.2.1))
    (qb.mono (fun _ e=>e.2.2.2.1)) (qb.mono (fun _ e=>e.2.2.2.2))
  have closed : ball (0:SpaceModel) (h/2)⊆closedBall (0:SpaceModel) (2*h) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith only [hh]))
  have eq := actualGraph_energy_pullback_ball w v z r (h/2) hr (by positivity)
    (all.mono (fun _ e hq=>e (closed hq)))
  have cube := horizon_centered_physical_cube_ball_bounds hh
  have iCube : IntegrableOn (fun y=>‖fderiv ℝ v y‖^2) (horizonCenteredPhysicalCube h) volume :=
    (actualGraph_square_gradient_integrableOn_ball v K lip 0 (2*h)).mono_set
      (cube.2.trans (closedBall_subset_ball (by linarith only [hh])))
  have mc := setIntegral_mono_set iCube
    (ae_of_all _ (fun y=>sq_nonneg ‖fderiv ℝ v y‖)) (ae_of_all _ (fun _ hx=>cube.1 hx))
  have C : (∫ y in horizonCenteredPhysicalCube h,‖fderiv ℝ v y‖^2)≤(V+1)^2*E := by simpa only [hAV] using pay v A
  change (∫ x in ball z (r*(h/2)),‖fderiv ℝ w x‖^2)≤r*((V+1)^2*E)
  rw [eq]
  exact mul_le_mul_of_nonneg_left (mc.trans C) hr.le

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_uniform_local_linear_H1
