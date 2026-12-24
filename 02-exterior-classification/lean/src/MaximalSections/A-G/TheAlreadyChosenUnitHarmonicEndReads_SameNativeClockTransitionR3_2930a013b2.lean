import C30RTod5TheAlreadyChosenUnitHarmonicChartReadsItsOwnCanonicalErnstPotentialAndPhysicalFourMetricR2
import C30RSeatSpin.OriginalPhysicalTheSameHarmonicEndAndRetainedFillingPageSupplyTheLiteralStationaryBlockBeforeReadingItsSolvedPressureR2
import C30RSeatHorizontalSourceClock

namespace EMClassification.Tod4
open Set Filter Function Matrix C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}
local notation "E" => SpaceTimeModel
local notation "Q" => C30RBase H

/-- The fixed harmonic spacetime writer and any actual receiving orbit
room have exactly the same original clock. This is an all-parameter
and all-real-time change of the actual physical tensor; it is not
restricted to a positive filling nor to a solved height. -/
theorem c30rTod5_the_actual_unit_harmonic_writer_and_each_real_native_room_have_the_same_sharp_tensor_at_every_time
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(k:OpenPartialHomeomorph Q SpaceModel)(p:Q)(x:SpaceModel)
    (hx:x∈k.target)(xn:x≠0):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let e:=extChartAt CutModel p
    let F:=e∘k.symm
    let J:=actualSpatialTransferMatrix (fderiv ℝ F x)
    let T:=actualFillingStationaryBlock J
    let X:=fun w:E=>(restMassActualProductChartRead N.product k 1 w).val
    ContMDiffOn CutModel CutModel ∞ k k.source→ContMDiffOn CutModel CutModel ∞ k.symm k.target→
    k.symm x∈e.source→
    ContDiffAt ℝ ∞ F x ∧ IsUnit J.det ∧
      ∀ (s t:ℝ), restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) (restTimeWrittenSlice t x)=
        T.transpose*c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (0,F x))*T:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro e F J T X ks ki kx
  have kyD:ContMDiffAt CutModel CutModel ∞ k.symm x:=ki.contMDiffAt (k.open_target.mem_nhds hx)
  have eD:ContMDiffAt CutModel 𝓘(ℝ,SpaceModel) ∞ e (k.symm x):=
    contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using kx)
  have Fd:ContDiffAt ℝ ∞ F x:=contMDiffAt_iff_contDiffAt.mp (eD.comp x kyD)
  let Y:=fun w:E=>actualAxisRepack.symm ((actualAxisRepack w).1,F (actualAxisRepack w).2)
  let t₀:=fun w:E=>(actualAxisRepack w).1
  let q:=fun w:E=>k.symm (actualAxisRepack w).2
  have same:X=ᶠ[𝓝 (restTimeWrittenSlice 0 x)](fun w=>(N.product (t₀ w,q w)).val):=by
    filter_upwards [] with w
    change (N.product ((1:ℝ)*w 0,k.symm (restActualGraphProjection w))).val=
      (N.product ((actualAxisRepack w).1,k.symm (actualAxisRepack w).2)).val
    rw [one_mul]
    rfl
  have bundle(t:ℝ):
      let z:=restTimeWrittenSlice t x
      IsUnit (actualChartJacobian Y z).det ∧
      ∀s,restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) z=
        T.transpose*c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (0,F x))*T:=by
    intro z
    have tz:restActualGraphProjection z=x:=rest_actual_graph_projection_slice t x
    have rp:actualAxisRepack z=(t,x):=Prod.ext (rest_time_written_slice_reads _ _ 0).1 tz
    have zK:restActualGraphProjection z∈k.target:=tz.symm ▸ hx
    have z0:restActualGraphProjection z≠0:=tz.symm ▸ xn
    have qz:q z∈e.source:=by change k.symm (actualAxisRepack z).2∈e.source; rw [rp]; exact kx
    have old:=c30rTod5_the_real_harmonic_ADM_tube_supplies_its_own_invertible_frame_and_unchanged_original_clock_and_log_covectors
      N k z zK z0 ks ki
    have reg:PhysicalRegularAt X z:=by
      constructor
      · simpa only [unit,inv_one,X] using old.1
      · let X₀:=fun w:E=>(restMassActualProductChartRead N.product k N.a⁻¹ w).val
        have XX:X₀=X:=by simp only [X₀,X,unit,inv_one]
        have via:Bijective (mfderiv STModel STModel X₀ z):=old.2.1
        rw [XX] at via
        exact via.1
    have germ:X=ᶠ[𝓝 z](fun w=>(N.product (t₀ w,q w)).val):=by
      filter_upwards [] with w
      change (N.product ((1:ℝ)*w 0,k.symm (restActualGraphProjection w))).val=
        (N.product ((actualAxisRepack w).1,k.symm (actualAxisRepack w).2)).val
      rw [one_mul]
      rfl
    obtain ⟨_,Ydet,_,_,G⟩:=
      the_actual_original_regular_end_writer_in_a_retained_region_produces_its_own_smooth_invertible_physical_time_and_orbit_frame_and_the_same_full_raw_metric_germ
        N Qe X t₀ q p z reg germ qz
    have b:actualChartJacobian Y z=T:=by
      have first:=c30rTod2_the_same_literal_time_leg_in_the_four_repack_makes_the_exact_stationary_spatial_block
        F z (by rw [rp];exact Fd.differentiableAt (by simp))
      dsimp only at first
      change actualChartJacobian Y z=
        actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ F (actualAxisRepack z).2)) at first
      rw [rp] at first
      exact first
    have target:F x∈e.target:=e.map_source kx
    let z₀:=actualAxisRepack.symm (0,F x)
    have zz:c30rInsideSource H p z₀:=by
      change (actualAxisRepack (actualAxisRepack.symm (0,F x))).2∈e.target
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using target
    have yt:Y z=z₀+t • eAxis 0:=by
      apply actualAxisRepack.injective
      rw [actual_axisRepack_translate]
      simp only [Y,z₀,rp,ContinuousLinearEquiv.apply_symm_apply,zero_add]
    refine ⟨Ydet,fun s=>?_⟩
    have h:= (G s).eq_of_nhds
    change (actualChartJacobian Y z).transpose*c30rGSharpFromOriginal N Qe p s (Y z)*actualChartJacobian Y z=
      restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) z at h
    rw [b,yt,(c30rTrueSourceScalarFlow N Qe p z₀ zz t s).2] at h
    exact h.symm
  have Ji:actualChartJacobian Y (restTimeWrittenSlice 0 x)=T:=by
    have z0 : actualAxisRepack (restTimeWrittenSlice 0 x)=(0,x):=
      Prod.ext (rest_time_written_slice_reads _ _ 0).1 (rest_actual_graph_projection_slice _ _)
    have e0:=c30rTod2_the_same_literal_time_leg_in_the_four_repack_makes_the_exact_stationary_spatial_block
      F (restTimeWrittenSlice 0 x) (by rw [z0];exact Fd.differentiableAt (by simp))
    dsimp only at e0
    rw [z0] at e0
    exact e0
  have Ju:= (bundle 0).1
  change IsUnit (actualChartJacobian Y (restTimeWrittenSlice 0 x)).det at Ju
  rw [Ji,show T=actualFillingStationaryBlock J from rfl,actualFilling_stationary_block_determinant] at Ju
  exact ⟨Fd,Ju,fun s t=>(bundle t).2 s⟩

/-- On the original chosen unit harmonic end, the normalized zero sharp
tensor at time zero has precisely the Ernst denominator and the optical
coefficient computed from the actual unscaled ADM fields. -/
theorem c30rTod5_the_same_unit_harmonic_mark_reads_the_actual_zero_sharp_matrix_in_its_unscaled_optical_data
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (k:OpenPartialHomeomorph Q SpaceModel)(e:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(b:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k e b):
    let C:=N.A.toPhysicalChart
    let ψ:=restMassActualOriginalHarmonicTwist H N.twist N.a N.a0 N.m N.A.inverseChart
    let Z:=restTimeWrittenSlice τ
    let U:=actualWeakErnstU (fun y=>C.ernst ψ (Z y))
    let f:=fun x=> -C.metric (Z x) 0 0
    let d:=fun x=>Complex.normSq (U x)
    let L:=fun x=>d x/(1-f x)
    let X:=fun w:E=>(restMassActualProductChartRead N.product k 1 w).val
    ∃R≥max N.productRadius N.cutRadius,∀x:SpaceModel,R<‖x‖→
      let p:=(N.product (0,k.symm x)).val
      c30rOriginalF H p=f x ∧ c30rGlobalL Qe 0 p=L x ∧
      restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe 0) (restTimeWrittenSlice 0 x)=
        horizontalSharpMetric (C.metric (Z x)) (frameUnit 0) 1 ((L x)^(-(2/3):ℝ)*d x):=by
  intro C ψ Z U f d L X
  letI:=H.actualOrbitChartedSpace
  obtain ⟨R,rb,read⟩:=
    c30rTod5_the_same_selected_unit_harmonic_chart_at_its_own_actual_zero_time_writes_the_literal_original_Ernst_and_four_metric
      N Qe unit qa qb qψ k e b AF
  obtain ⟨_,_,_,bookG,bookU⟩:=
    the_actual_harmonic_receipt_produces_the_full_smooth_metric_and_Ernst_word_prices_and_the_faster_actual_mixed_row_on_one_and_the_same_uncut_exterior H τ N
  refine ⟨R,rb,?_⟩
  intro x hx p
  let y:=restTimeWrittenSlice 0 x
  let J:=mfderiv STModel STModel X y
  let g:=C.metric (Z x)
  let T:=frameUnit 0
  have pp:X y=p:=by
    change (N.product ((1:ℝ)*y 0,k.symm (restActualGraphProjection y))).val=_
    rw [rest_actual_graph_projection_slice,(rest_time_written_slice_reads 0 x 0).1,mul_zero]
  obtain ⟨time,values,er⟩:=read x hx
  change J (eAxis 0)=H.T (X y) at time
  rw [pp] at time
  have raw (i j:Ix4):H.g p (J (eAxis i)) (J (eAxis j))=g i j:=by
    have eq:= (values i j).trans (congrArg (fun B:R4=>B i j) (bookG x))
    change H.g (X y) (J (eAxis i)) (J (eAxis j))=g i j at eq
    rwa [pp] at eq
  have norm:c30rOriginalF H p=f x:=by
    change -(H.g p (H.T p) (H.T p))= -(g 0 0)
    exact (congrArg (fun v:E=> -(H.g p v v)) time.symm).trans
      (congrArg (fun v:ℝ=> -v) (raw 0 0))
  have er0:(1-actualPhysicalErnst H Qe.a Qe.b Qe.ψ p)/2=U x:=by
    have hE:=er.trans (bookU x)
    change (1-actualPhysicalErnst H Qe.a Qe.b Qe.ψ (X y))/2=U x at hE
    rwa [pp] at hE
  have dd:actualPhysicalD H Qe.a Qe.b Qe.ψ 0 p=d x:=by
    change Complex.normSq (denominator ((1-actualPhysicalErnst H Qe.a Qe.b Qe.ψ p)/2) _) = _
    rw [er0]
    simp [denominator,d]
  have q0:c30rSourceLambda 0=1:=by norm_num [c30rSourceLambda]
  have here:c30rGlobalL Qe 0 p=L x:=by rw [c30rGlobalL,q0,norm,dd];simp [sharpQ,L]
  have Gnorm:sharpNorm g T=f x:=by
    change -frameTwoEval g (frameUnit 0) (frameUnit 0)=f x
    rw [frameTwoEval_axes]
  have col(i:Ix4):(g *ᵥ T) i=H.g p (H.T p) (J (eAxis i)):=by
    have step:(g *ᵥ T) i=g i 0:=by simp [T,frameUnit,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    exact step.trans ((raw i 0).symm.trans
      ((congrArg (fun v:E=>H.g p (J (eAxis i)) v) time).trans
        (actualMetric_symmetry H.g H.lorentz p (J (eAxis i)) (H.T p))))
  refine ⟨norm,here,?_⟩
  ext i j
  change c30rGlobalSharpTensor Qe 0 (X y) (J (eAxis i)) (J (eAxis j))=
    horizontalSharpMetric g T 1 ((L x)^(-(2/3):ℝ)*d x) i j
  rw [pp,c30rGlobalSharpEval,c30rSharpFactor,here,dd,c30rRankWeight,q0,norm]
  simp only [horizontalSharpMetric,horizontalSharpBase,Gnorm,Matrix.smul_apply,smul_eq_mul,
    Matrix.sub_apply,rankTerm_slot,col]
  exact congrArg (fun q:ℝ=>(L x)^(-(2/3):ℝ)*d x*
    (q-(sharpC 1 (f x)/sharpQ 1 (f x)^2)*(H.g p (H.T p) (J (eAxis i))*H.g p (H.T p) (J (eAxis j))))) (raw i j)

#print axioms c30rTod5_the_actual_unit_harmonic_writer_and_each_real_native_room_have_the_same_sharp_tensor_at_every_time
#print axioms c30rTod5_the_same_unit_harmonic_mark_reads_the_actual_zero_sharp_matrix_in_its_unscaled_optical_data
end
end EMClassification.Tod4

