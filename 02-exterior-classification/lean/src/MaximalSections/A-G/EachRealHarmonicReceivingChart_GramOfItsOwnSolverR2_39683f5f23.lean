import C30RTod5TheTrueCartesianPhysicalHomeTransfersToAnExplicitlyRegisteredOldSolverAndItsIdenticalReferenceGram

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
theorem c30rTod5_the_same_extra_cartesian_receiver_of_a_filled_point_reads_its_current_full_matrix_in_every_genuine_stationary_room
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    {S₀:Set ℝ}(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q A L R S₀)
    (k:OpenPartialHomeomorph (C30RBase H) SpaceModel)
    (e:OpenPartialHomeomorph (ActualFillingDouble d) SpaceModel)
    (fwd:∀x∈e.source,x.val.2.val∈k.source ∧ e x=k x.val.2.val)
    (x:ActualFillingDouble d)(xe:x∈e.source)(xp:0<d x.val.2)
    (old:Bool×C30RBase H)(terminal:T)(G:Matrix Ix4 Ix4 ℝ)(s:ℝ)(hs:s∈S₀):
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
        Z.actualTensor s i (C.chart i x)=J.transpose*G*J)→
    ∀j:C30RTod5SignedFillIndex H T,x∈(C.chart j).source→
      let f:=(C.chart j)∘e.symm
      let J:=actualSpatialTransferMatrix (fderiv ℝ f (e x))
      let E:=actualFillingStationaryBlock J
      ContDiffAt ℝ ∞ f (e x) ∧ IsUnit J.det ∧
      G=E.transpose*Z.actualTensor s j (C.chart j x)*E:=by
  letI:=H.actualOrbitChartedSpace
  intro C Z ks ki home j xj f J E
  obtain ⟨i,xi,P,dp,pr,tensor⟩:=home
  obtain ⟨dF,_,_,read⟩:=
    c30rTod5_a_literal_native_cartesian_metric_reading_in_one_actual_room_pays_all_actual_solver_homes_at_the_same_event
      C S₀ Z s hs e i j x xi xj xe G P dp pr tensor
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
#print axioms EMClassification.Tod4.c30rTod5_the_same_extra_cartesian_receiver_of_a_filled_point_reads_its_current_full_matrix_in_every_genuine_stationary_room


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
/-- The reference measure of the old solver is its original
time-zero Gram. The actual extra Cartesian coordinate from one
genuine installed room pays precisely this same Gram in every
chosen old solver coordinate. -/
theorem c30rTod5_the_actual_sharp_solver_and_its_original_reference_atlas_have_their_two_distinct_cartesian_matrix_readings_in_same_receiver
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    {S₀:Set ℝ}(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q A L R S₀)
    (k:OpenPartialHomeomorph (C30RBase H) SpaceModel)
    (e:OpenPartialHomeomorph (ActualFillingDouble d) SpaceModel)
    (fwd:∀x∈e.source,x.val.2.val∈k.source ∧ e x=k x.val.2.val)
    (x:ActualFillingDouble d)(xe:x∈e.source)(xp:0<d x.val.2)
    (old:Bool×C30RBase H)(terminal:T)(G G₁:Matrix Ix4 Ix4 ℝ)(s:ℝ)(hs:s∈S₀):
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
        Z.actualTensor s i (C.chart i x)=J.transpose*G*J)→
    (∃i:C30RTod5SignedFillIndex H T, x∈(C.chart i).source ∧
      ∃P:SpaceModel→SpaceModel,
        DifferentiableAt ℝ P (C.chart i x) ∧
        e∘(C.chart i).symm=ᶠ[𝓝 (C.chart i x)] P ∧
        let J:=actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ P (C.chart i x)))
        Z.actualTensor 1 i (C.chart i x)=J.transpose*G₁*J)→
    letI:=C.sameChartedSpace d

    ∀(j:ActualFillingDouble d→C30RTod5SignedFillIndex H T)
      (J:∀w,w∈(C.chart (j w)).source),
      ∀(A':ActualSpatialMetricAtlas (ActualFillingDouble d))(F:C30RTod5ActualSameFillingSharpFamily A'),
        (∀x,A'.chart x=C.chart (j x))→
        (∀w y,A'.metric w y=actualFillingAdaptedSpatialMetric (Z.actualTensor 1 (j w) y))→
        (∀w y,F.G s w y=Z.actualTensor s (j w) y)→
        ∀p:ActualFillingDouble d,x∈(A'.chart p).source→
          let y:=(A'.chart p) x
          let H:=(F.nativeSharp s).metricAt 0 p (actualFillingNativeADMRead p y)
          let f:=A'.chart p∘e.symm
          let J:=actualSpatialTransferMatrix (fderiv ℝ f (e x))
          let E:=actualFillingStationaryBlock J
          H.det<0 ∧ H.transpose=H ∧ actualFillingAdaptedSpatialMetric G₁=actualNativeSpatialMetricPull (A'.metric p) f (e x) ∧
            ContDiffAt ℝ ∞ f (e x) ∧ IsUnit J.det ∧ G=E.transpose*H*E:=by
  letI:=H.actualOrbitChartedSpace
  intro C Z ks ki home home₁ j JS A' F registered measured read p xs y Hy f J E
  letI:=C.sameChartedSpace d
  have hc:A'.chart p=C.chart (j p):=registered p
  have xo:x∈(C.chart (j p)).source:=hc ▸ xs

  have yy:y=C.chart (j p) x:=congrArg (fun q:OpenPartialHomeomorph (ActualFillingDouble d) SpaceModel=>q x) hc
  have eq:Hy=Z.actualTensor s (j p) y:=(F.nativeSharpReadsAllOriginalMetricSlots s 0 p y).trans (read p y)
  have gram:A'.metric p y=actualFillingAdaptedSpatialMetric (Z.actualTensor 1 (j p) y):=measured p y
  have syn:=Z.physical_sign_and_frame hs (i:=j p) ((C.chart (j p)).map_source xo)
  obtain ⟨sm,Ju,rev⟩:=
    c30rTod5_the_same_extra_cartesian_receiver_of_a_filled_point_reads_its_current_full_matrix_in_every_genuine_stationary_room
      N Q W k e fwd x xe xp old terminal G s hs ks ki home (j p) xo
  have vf:f=(C.chart (j p))∘e.symm:=by unfold f;rw [hc]
  obtain ⟨_,_,oldGram⟩:=
    c30rTod5_the_same_extra_cartesian_receiver_of_a_filled_point_reads_its_current_full_matrix_in_every_genuine_stationary_room
      N Q W k e fwd x xe xp old terminal G₁ 1 W.one ks ki home₁ (j p) xo
  have pEq:f (e x)=y:=by change A'.chart p (e.symm (e x))=A'.chart p x;rw [e.left_inv xe]
  have old:actualFillingAdaptedSpatialMetric G₁=actualNativeSpatialMetricPull (A'.metric p) f (e x):=by
    change actualFillingAdaptedSpatialMetric G₁=J.transpose*A'.metric p (f (e x))*J
    rw [pEq,gram,yy]
    have direct : G₁=E.transpose*Z.actualTensor 1 (j p) (C.chart (j p) x)*E:=by
      dsimp only [E,J]
      rw [vf]
      exact oldGram
    rw [direct,show E=actualFillingStationaryBlock J from rfl,actualFilling_true_spatial_block_overlap]
  refine ⟨by rw [eq,yy];exact syn.1,by rw [eq,yy];exact syn.2.1,old,?_ ,?_ ,?_⟩
  · rw [vf]
    exact sm
  · dsimp only [J]
    rw [vf]
    exact Ju
  · dsimp only [E,J]
    rw [vf,eq,yy]
    exact rev

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_sharp_solver_and_its_original_reference_atlas_have_their_two_distinct_cartesian_matrix_readings_in_same_receiver
