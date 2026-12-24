import C30RSeatEndsThePhysicallyRegisteredOldAndCompletedTwoAxisChartsShareTheirActualJointNormalFlightOnTheWholePositiveWedgeR2
open Filter Set Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M]
local notation "E" => SpaceTimeModel

/-- The equality is imposed only in the genuine open exterior.  At an attained
corner its full signed realisation is differentiable, so the two actual derivative
columns have exactly the original Lorentz map's reciprocal eigenvalues. -/
theorem a_true_stationary_return_on_the_open_quadrant_gives_both_normal_columns_and_the_entire_fixed_angular_block_of_the_same_attained_signed_chart
    (H:ClassificationInput (M:=M) (S:=S))(s a:ℝ)(j:E→M)(p:E)(pa:p 0=0)(pb:p 1=0)
    (sm:MDifferentiableAt NativeSpaceTimeModel STModel j p)
    (openEq:∀ᶠ z in 𝓝 p,0<z 0→0<z 1→j (gncActualFourQuadrantBoost a z)=H.flow.eval s (j z)):
    let D:=mfderiv NativeSpaceTimeModel STModel j p
    H.flow.eval s (j p)=j p ∧
      H.framePush s (j p) (D (eAxis 0))=a • D (eAxis 0) ∧
      H.framePush s (j p) (D (eAxis 1))=a⁻¹ • D (eAxis 1) ∧
      H.framePush s (j p) (D (eAxis 2))=D (eAxis 2) ∧
      H.framePush s (j p) (D (eAxis 3))=D (eAxis 3):=by
  classical
  intro D
  let Q:Set E:={z|0<z 0 ∧ 0<z 1}
  let B:=gncActualFourQuadrantBoost a
  let Φ:=H.flow.eval s
  have fixed:B p=p:=gnc_actual_four_quadrant_boost_fixes_whole_label_axis a p pa pb
  have qp:p∈closure Q:=by
    simpa only [univ_inter] using the_two_positive_normal_coordinates_are_dense_in_the_genuine_closed_quadrant_of_each_open_room univ isOpen_univ p (mem_univ _) (le_of_eq pa.symm) (le_of_eq pb.symm)
  have qo:IsOpen Q:=(isOpen_lt continuous_const (axisRead 0).continuous).inter (isOpen_lt continuous_const (axisRead 1).continuous)
  have cv:Convex ℝ Q:=(convex_halfSpace_gt (axisRead 0).toLinearMap.isLinear (0:ℝ)).inter (convex_halfSpace_gt (axisRead 1).toLinearMap.isLinear (0:ℝ))
  have uq:UniqueMDiffWithinAt NativeSpaceTimeModel Q p:=by
    apply uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr
    apply uniqueDiffWithinAt_convex cv _ qp
    rw [qo.interior_eq]
    refine ⟨eAxis 0+eAxis 1,?_⟩
    simp [Q,eAxis]
  letI :(𝓝[Q] p).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp qp
  have dB:MDifferentiableAt NativeSpaceTimeModel NativeSpaceTimeModel B p:=
    mdifferentiableAt_iff_differentiableAt.mpr (gnc_actual_four_quadrant_boost_has_true_fderiv a p).differentiableAt
  have sB:MDifferentiableAt NativeSpaceTimeModel STModel j (B p):=fixed.symm ▸ sm
  have dΦ:MDifferentiableAt STModel STModel Φ (j p):=
    (H.flow_smooth.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by decide) _
  have bder:MDifferentiableAt NativeSpaceTimeModel STModel (j∘B) p:=sB.comp p dB
  have fder:MDifferentiableAt NativeSpaceTimeModel STModel (Φ∘j) p:=dΦ.comp p sm
  have eq:(j∘B)=ᶠ[𝓝[Q] p](Φ∘j):=by
    filter_upwards [openEq.filter_mono nhdsWithin_le_nhds,(self_mem_nhdsWithin:Q∈𝓝[Q] p)] with z hz q
    exact hz q.1 q.2
  have val:(j∘B) p=(Φ∘j) p:=tendsto_nhds_unique_of_eventuallyEq bder.continuousAt.continuousWithinAt fder.continuousAt.continuousWithinAt eq
  have dx:=eq.mfderivWithin_eq (I:=NativeSpaceTimeModel) (I':=STModel) val
  rw [mfderivWithin_eq_mfderiv uq bder,mfderivWithin_eq_mfderiv uq fder,
    mfderiv_comp p sB dB,mfderiv_comp p dΦ sm,mfderiv_eq_fderiv,fixed] at dx
  have col(v:E):D (fderiv ℝ B p v)=H.framePush s (j p) (D v):=DFunLike.congr_fun dx v
  obtain ⟨e0,e1,e2,e3⟩:=gnc_actual_four_quadrant_boost_true_derivative_normal_eigenvalues a p
  have cc:Φ (j p)=j p:=by
    change j (B p)=Φ (j p) at val;rw [fixed] at val;exact val.symm
  exact ⟨cc,(col _).symm.trans ((congrArg D e0).trans (D.map_smul _ _)),(col _).symm.trans ((congrArg D e1).trans (D.map_smul _ _)),(col _).symm.trans (congrArg D e2),(col _).symm.trans (congrArg D e3)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_true_stationary_return_on_the_open_quadrant_gives_both_normal_columns_and_the_entire_fixed_angular_block_of_the_same_attained_signed_chart
