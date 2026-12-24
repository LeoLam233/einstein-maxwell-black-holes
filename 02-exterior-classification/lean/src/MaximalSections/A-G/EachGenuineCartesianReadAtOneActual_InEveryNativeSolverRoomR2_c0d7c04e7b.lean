import C30RTod5EachExtraActualHarmonicCartesianReceiverKeepsReciprocalNativeDifferentialsToEveryOriginalRetainedPageChartR3
import C30RTod5BothActualSpatialAnnularRechartsAreMutualDifferentialsAndTransportTheSameGraphMatrixBothWaysR4
import C30RTod5TheGenuineHarmonicCartesianReadingOfOnePhysicalRoomTransportsAllSixteenSlotsToTheActualNativeChartOfTheSameSolvedFillingR4

namespace EMClassification.Tod4
open Set Function Filter Topology Matrix
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.StationaryTransform
open Tod3.SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false

variable {M S E T I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [NormedAddCommGroup E][NormedSpace ℝ E][Fintype I]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
 {K:Set (C30RBase H)}{d:K→ℝ}
 {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
 {L:(ℝ×E)≃L[ℝ]SpaceModel}
 {R:C30RTod5ActualSameTruncationShellRoster A L I}


set_option maxHeartbeats 0 in
/-- There is no second reference metric in the extra Cartesian
receiver. One real physical home pays the reciprocal derivatives
and the exact covariant tensor in every old solver home. -/
theorem c30rTod5_one_actual_outer_cartesian_tensor_read_in_one_physical_home_has_its_native_graph_columns_in_every_solver_home
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    {S₀:Set ℝ}(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q A L R S₀)
    (k:OpenPartialHomeomorph (C30RBase H) SpaceModel)
    (e:OpenPartialHomeomorph (ActualFillingDouble d) SpaceModel)
    (fwd:∀x∈e.source,x.val.2.val∈k.source ∧ e x=k x.val.2.val)
    (x:ActualFillingDouble d)(xe:x∈e.source)(xp:0<d x.val.2)
    (old:Bool×C30RBase H)(terminal:T)(G:Matrix Ix4 Ix4 ℝ):
    letI:=H.actualOrbitChartedSpace
    let C:=A.closedWrittenDoubleCover.repackNative L
    let Z:=W.actualWholePhysicalFill old terminal
    ContMDiffOn CutModel CutModel ∞ k k.source→
    ContMDiffOn CutModel CutModel ∞ k.symm k.target→
    (∃i:C30RTod5SignedFillIndex H T, x∈(C.chart i).source ∧
      ∃P:SpaceModel→SpaceModel,
        DifferentiableAt ℝ P (C.chart i x) ∧
        e∘(C.chart i).symm=ᶠ[𝓝 (C.chart i x)] P ∧
        let J:=actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ P (C.chart i x)))
        Z.actualTensor 1 i (C.chart i x)=J.transpose*G*J)→
    ∀j:C30RTod5SignedFillIndex H T,x∈(C.chart j).source→
      let f:=(C.chart j)∘e.symm
      let J:=actualSpatialTransferMatrix (fderiv ℝ f (e x))
      let E:=actualFillingStationaryBlock J
      ContDiffAt ℝ ∞ f (e x) ∧ IsUnit J.det ∧
      G=E.transpose*Z.actualTensor 1 j (C.chart j x)*E:=by
  letI:=H.actualOrbitChartedSpace
  intro C Z ks ki home j xj f J E
  obtain ⟨i,xi,P,dp,pr,tensor⟩:=home
  obtain ⟨dF,_,_,read⟩:=
    c30rTod5_a_literal_native_cartesian_metric_reading_in_one_actual_room_pays_all_actual_solver_homes_at_the_same_event
      C S₀ Z 1 W.one e i j x xi xj xe G P dp pr tensor
  obtain ⟨q,hq⟩:=A.cover_pos x.val.2 xp
  have a₀:=actualFillingDouble_abs_coordinate d A.dnonneg x
  have ne:x.val.1≠0:=by intro E;rw [E,abs_zero] at a₀;exact xp.ne' a₀.symm
  have core:∃b:Bool,x∈(C.chart (.inl (b,q))).source:=by
    by_cases p:0<x.val.1
    · refine ⟨true,?_⟩
      change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inl (true,q))).source
      rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inl (true,q))]
      exact ⟨hq,p⟩
    · refine ⟨false,?_⟩
      change x∈(A.closedWrittenDoubleCover.repackNativeChart L (.inl (false,q))).source
      rw [A.closedWrittenDoubleCover.repackNativeChart_source L (.inl (false,q))]
      exact ⟨hq,lt_of_le_of_ne (le_of_not_gt p) ne⟩
  obtain ⟨b,xb⟩:=core
  let i₀:C30RTod5SignedFillIndex H T:=.inl (b,q)
  let g:=(C.chart i₀)∘e.symm
  let F:=C.trueTransition i₀ j
  have gc:ContDiffAt ℝ ∞ g (e x):=
    (c30rTod5_the_real_harmonic_cartesian_chart_and_every_original_signed_page_chart_have_their_exact_two_smooth_transition_germs
      N Q W k e fwd b q x xe xb ks ki).2.2.2
  have gx:g (e x)=C.chart i₀ x:=congrArg (C.chart i₀) (e.left_inv xe)
  have loc:=C.true_transition_reads_the_same_point i₀ j x xb xj
  have fc:ContDiffAt ℝ ∞ F (g (e x)):=by
    rw [gx]
    exact (C.true_transition_smooth i₀ j).contDiffAt ((C.true_transition_domain_open i₀ j).mem_nhds loc.1)
  have fg:f=ᶠ[𝓝 (e x)] F∘g:=by
    have v:∀ᶠ y in 𝓝 (e x),g y∈(C.chart i₀).target:=
      gc.continuousAt.eventually (by rw [gx];exact (C.chart i₀).open_target.eventually_mem ((C.chart i₀).map_source xb))
    let U:=e.target∩e.symm ⁻¹' (C.chart i₀).source
    have Uo:IsOpen U:=e.continuousOn_symm.isOpen_inter_preimage e.open_target (C.chart i₀).open_source
    have ey:e x∈U:=⟨e.map_source xe,by change e.symm (e x)∈(C.chart i₀).source;rw [e.left_inv xe];exact xb⟩
    filter_upwards [Uo.eventually_mem ey] with y hy
    change C.chart j (e.symm y)=C.chart j ((C.chart i₀).symm ((C.chart i₀) (e.symm y)))
    rw [(C.chart i₀).left_inv (show e.symm y∈(C.chart i₀).source from hy.2)]
  have smooth:ContDiffAt ℝ ∞ f (e x):=(fc.comp _ gc).congr_of_eventuallyEq fg
  obtain ⟨_,_,Ju,rev⟩:=
    c30rTod5_the_true_cartesian_and_native_chart_changes_have_mutually_inverse_spatial_and_stationary_four_columns e (C.chart j) x xe xj dF
      (smooth.differentiableAt (by simp))
  exact ⟨smooth,Ju,rev G _ read⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_actual_outer_cartesian_tensor_read_in_one_physical_home_has_its_native_graph_columns_in_every_solver_home
