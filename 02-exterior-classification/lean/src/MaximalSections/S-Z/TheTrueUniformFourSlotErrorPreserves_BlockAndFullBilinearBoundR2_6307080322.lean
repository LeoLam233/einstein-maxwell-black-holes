import C30RTod5TheActualFourNativeMetricRowsGiveTheirOwnUniformBilinearBoundWithoutChangingTheCoframe
import C30RTod5TheSameActualDegenerateGaussianGramHasItsExactBoundedAndCoercivePhysicalClockFrameR4

namespace EMClassification.Tod4
open Set Function Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.RestHarmonic Tod3.Recovery
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Compare the physical rescaled Gram and its actual same-angle limit
in one and the same family of written columns. The estimate uses
all sixteen physical entries, not the signature of a substitute. -/
theorem c30rTod5_the_actual_four_written_metric_error_bounds_the_operator_difference_in_the_same_native_frame
    {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]
    (g G:Cov2)(z:SpaceTimeModel)(J:V→L[ℝ]SpaceTimeModel)(η C:ℝ)(η0:0≤η)(C0:0≤C)
    (err:∀i j:Ix4,|g z i j-G z i j|≤η)
    (legs:∀u i,|(J u).ofLp i|≤C*‖u‖):
    ‖(chartB g z).bilinearComp J J-(chartB G z).bilinearComp J J‖≤16*η*C^2 := by
  let B:=chartB g z-chartB G z
  let S:=fun _:SpaceTimeModel=>g z-G z
  have axes(i j:Ix4):S z i j=B (eAxis i) (eAxis j):=by
    simp only [S,B,Matrix.sub_apply,ContinuousLinearMap.sub_apply,chartB_axes]
  have read(u v:V):
    ((chartB g z).bilinearComp J J-(chartB G z).bilinearComp J J) u v=
      frameTwoEval (g z-G z) (J u).ofLp (J v).ofLp:=by
    change B (J u) (J v)=_
    exact (norm_chartB_eq_bilinear_from_same_axes S z (J u) (J v) B axes).symm.trans
      (kn_actual_original_frame_matrix_on_real_coordinate_vectors_equals_the_continuous_tensor_on_the_same_vectors
        S z (J u).ofLp (J v).ofLp).symm
  exact c30rTod5_the_actual_four_native_metric_slots_bound_the_operator_norm_in_the_same_physical_columns
    _ _ (fun u=>(J u).ofLp) η C η0 C0 read err legs

/-- Positive normalized spatial price in a true limiting clock frame
survives a uniformly small actual physical bilinear error. -/
theorem c30rTod5_a_true_clock_spatial_block_keeps_its_coercivity_and_full_operator_bound_under_its_actual_small_error
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (B G:(ℝ×E)→L[ℝ](ℝ×E)→L[ℝ]ℝ)(m K:ℝ)(mp:0<m)
    (model:∀w:E,(2*m)*‖w‖^2≤G (0,w) (0,w))(bd:‖G‖≤K)(err:‖B-G‖≤m):
    ‖B‖≤K+m ∧ ∀w:E,m*‖w‖^2≤B (0,w) (0,w):=by
  have eq:B=(B-G)+G:=by abel
  have no:‖B‖≤‖B-G‖+‖G‖:=by
    calc
      _=‖(B-G)+G‖:=congrArg norm eq
      _≤_:=norm_add_le (B-G) G
  refine ⟨no.trans (by linarith only [err,bd]),?_⟩
  intro w
  let u:ℝ×E:=(0,w)
  have un:‖u‖=‖w‖:=by change ‖((0:ℝ),w)‖=‖w‖;simp [Prod.norm_def]
  have h₀:‖(B-G) u‖≤m*‖u‖:=((B-G).le_opNorm u).trans (mul_le_mul_of_nonneg_right err (norm_nonneg _))
  have h₁:|(B-G) u u|≤m*‖w‖^2:=by
    rw [←Real.norm_eq_abs]
    calc
      _≤‖(B-G) u‖*‖u‖:=((B-G) u).le_opNorm u
      _≤(m*‖u‖)*‖u‖:=mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)
      _=_:=by rw [un];ring
  have h₂:=neg_le_of_abs_le h₁
  change -(m*‖w‖^2)≤B u u-G u u at h₂
  exact (show m*‖w‖^2≤B u u by linarith only [h₂,model w])

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_four_written_metric_error_bounds_the_operator_difference_in_the_same_native_frame
#print axioms EMClassification.Tod4.c30rTod5_a_true_clock_spatial_block_keeps_its_coercivity_and_full_operator_bound_under_its_actual_small_error
