import C30RSeatEndsTheActualFrozenMaterialTimeAtEachOldSectionEventCarriesTheUnsignedReferenceDensityWithExactlyTheOrientationOfItsOwnSourceChartR4
import C30RSeatEndsTheActualStationaryActionOnEitherPhysicalEndGivesItsOwnSignedTimeColumnAndItsTrueAngularDriftAtTheZeroTimeCutOfEveryOriginalChart
import C30RSeatEndsEveryTrueFiniteLabelOfTheSameSignedDegreeSectionPaysItsOwnPositiveTimeColumnAndFutureObserverConormalOnAWholeMaterialOldGraphGermR4
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators Matrix
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4 Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford
noncomputable section
set_option autoImplicit false
variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- For a reference specified by its actual DOC-valued lift, the three
projection columns and the positive receiving four-frame hold at one
and the same original spacetime event, in the *actual* clock of a
possibly rebased global stationary product. -/
theorem the_true_frozen_material_projection_at_any_real_old_graph_event_reads_its_genuine_stationary_product_columns_and_the_same_positive_four_volume
    (H:ClassificationInput (M:=M) (S:=S))(o:ActualOrientationOn H.outside):
    let N:=H.actualOutsideOpen;let Q:=OrbitSpace H.flow H.outside
    letI : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    ∀(s:(ℝ×Q)≃N),
      ContMDiff (RModel.prod CutModel) STModel ∞ s → ContMDiff STModel (RModel.prod CutModel) ∞ s.symm →
      (∀t q,H.actualOrbitProjection (s (t,q))=q) →
      (∀t q,(s (t,q)).val=H.flow.eval t (s (0,q)).val) →
    ∀(e:OpenPartialHomeomorph Q SpaceModel),
      ContMDiffOn CutModel NativeSpaceModel ∞ e e.source →
      ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
      (∀v∈e.target,∀t:ℝ,∀a:M,let ψ:=fun y:SpaceModel=>(s (t,e.symm y)).val
        ψ v∈(extChartAt STModel a).source→
        0<o.sign a (extChartAt STModel a (ψ v))*(restMassActualNativeSectionAmbientFrame H ψ a v).det) →
    ∀(f:SpaceModel→N)(x:SpaceModel),
      ContMDiffAt NativeSpaceModel STModel ∞ f x → H.actualOrbitProjection (f x)∈e.source →
    ∀a:M,(f x).val∈(extChartAt STModel a).source →
      let c:=extChartAt STModel a;let p:=(f x).val
      let τ:=fun z:SpaceModel=>(s.symm (f z)).1;let b:=fun z:SpaceModel=>e (H.actualOrbitProjection (f z))
      let T:=chartForward a p (H.T p)
      let V:=fderiv ℝ (fun y:SpaceModel=>c (s (τ x,e.symm y)).val) (b x)
      (∀v,fderiv ℝ (fun z:SpaceModel=>c (f z).val) x v=fderiv ℝ τ x v • T+V (fderiv ℝ b x v)) ∧
      0<o.sign a (c p)*(restMassActualSectionFrame T V).det:=by
  intro N Q
  letI : ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  intro s ss si proj flow e es ei signs f x fs ex a ha c p τ b T V
  let t:=fun v:N=>(s.symm v).1
  have st:ContMDiff STModel RModel ∞ t:=contMDiff_fst.comp si
  have sp(v:N):s.symm v=(t v,H.actualOrbitProjection v):=by
    refine Prod.ext rfl ?_
    have h:=proj (s.symm v).1 (s.symm v).2
    change H.actualOrbitProjection (s (s.symm v))=(s.symm v).2 at h
    rw [s.apply_symm_apply] at h
    exact h.symm
  have ex':b x∈e.target:=e.map_source ex
  let Ψ:=fun v:ℝ×SpaceModel=>c (s (v.1,e.symm v.2)).val
  let w:ℝ×SpaceModel:=(τ x,b x)
  let I:=ContinuousLinearMap.inr ℝ ℝ SpaceModel
  have hit:s (τ x,e.symm (b x))=f x:=by
    change s (t (f x),e.symm (e (H.actualOrbitProjection (f x))))=_
    rw [e.left_inv ex,←sp,s.apply_symm_apply]
  obtain ⟨_,_,rs,_,_,_,columns⟩:=
    H.the_actual_registered_stationary_product_at_its_own_clock_supplies_all_physical_derivatives_of_the_true_one_section_projection_into_its_given_orbit_chart
      t s.symm st ss sp flow f x fs e ex (es.contMDiffAt (e.open_source.mem_nhds ex))
       (ei.contMDiffAt (e.open_target.mem_nhds ex')) a ha
  change ContDiffAt ℝ ∞ Ψ w at rs
  have eq:V=(fderiv ℝ Ψ w).comp I:=by
    let γ:=fun y:SpaceModel=>(τ x,y)
    have g:HasFDerivAt γ I (b x):=(hasFDerivAt_const (τ x) _).prodMk (hasFDerivAt_id _)
    exact ((rs.differentiableAt (by simp)).hasFDerivAt.comp (b x) g).fderiv
  refine ⟨?_,?_⟩
  · intro v
    rw [eq]
    exact columns v
  · let ψ:=fun y:SpaceModel=>(s (τ x,e.symm y)).val
    have atp:ψ (b x)=p:=congrArg Subtype.val hit
    have hp:ψ (b x)∈c.source:=atp.symm ▸ ha
    have pos:=signs (b x) ex' (τ x) a hp
    change 0<o.sign a (c (ψ (b x)))*
      (restMassActualSectionFrame (writtenGenerator H.flow a (c (ψ (b x)))) V).det at pos
    rw [atp,writtenGenerator_eq_actual H a _ (c.map_source ha),c.left_inv ha] at pos
    exact pos


/-- Physical form of the local sign rule. Time is centered at THIS old event
before obtaining the three frozen columns; hence no orientation along a
long stationary time curve, a positive source chart, or an angular
diffeomorphism at the old height is required. Only the real stationary
action germ and the actual old defining function enter the comparison. -/
theorem the_same_actual_old_section_event_and_its_own_defining_scalar_give_the_full_frozen_reference_determinant_as_a_positive_multiple_of_its_native_oriented_source_Jacobian
    (H:ClassificationInput (M:=M) (S:=S))(o:ActualOrientationOn H.outside)
    (B B':ActualSpatialMetricAtlas Y)(ι:Y→M)(P:RestActualSpatialSectionCoordinates B ι H.outside)
    (ε:Y→ℝ)(sq:∀p,ε p*ε p=1)(flip:∀p z,B'.chart p z=ε p • B.chart p z)
    (coor:∀p,ε p=P.futurePhysicalSign o p (B.chart p p))
    (rank:∀p y,y∈(B.chart p).target→(P.futureFrameAt p y).det≠0):
    let N:=H.actualOutsideOpen;let Q:=OrbitSpace H.flow H.outside
    letI :ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    ∀(s:(ℝ×Q)≃N),ContMDiff (RModel.prod CutModel) STModel ∞ s→ContMDiff STModel (RModel.prod CutModel) ∞ s.symm→
      (∀t q,H.actualOrbitProjection (s (t,q))=q)→(∀t q,(s (t,q)).val=H.flow.eval t (s (0,q)).val)→
    ∀(e:OpenPartialHomeomorph Q SpaceModel),ContMDiffOn CutModel NativeSpaceModel ∞ e e.source→
      ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target→
      (∀v∈e.target,∀t:ℝ,∀a:M,let σ:=fun y:SpaceModel=>(s (t,e.symm y)).val
        σ v∈(extChartAt STModel a).source→
        0<o.sign a (extChartAt STModel a (σ v))*(restMassActualNativeSectionAmbientFrame H σ a v).det)→
    ∀(j:SpaceTimeModel→M)(χ:SpaceModel→Y)(f:SpaceModel→N)(h:SpaceModel→ℝ)(x:SpaceModel)
      (ζ:ℝ)(u:ℝ→SpaceModel)(d:M→ℝ),let p:=χ x;let r:=ι p;let z:=restTimeWrittenSlice 0 x
      h x=0→DifferentiableAt ℝ h x→ContinuousAt χ x→DifferentiableAt ℝ ((B.chart p)∘χ) x→
      ContMDiffAt NativeSpaceTimeModel STModel ∞ j z→Injective (mfderiv NativeSpaceTimeModel STModel j z)→
      ContMDiffAt NativeSpaceModel STModel ∞ f x→H.actualOrbitProjection (f x)∈e.source→
      ((ι∘χ)=ᶠ[𝓝 x] fun y=>j (restTimeWrittenSlice (h y) y))→
      ((fun y=>(f y).val)=ᶠ[𝓝 x] fun y=>j (restTimeWrittenSlice 0 y))→
      u 0=x→DifferentiableAt ℝ u 0→
      ((fun t:ℝ=>H.flow.eval t (j z))=ᶠ[𝓝 0] fun t=>j (restTimeWrittenSlice (ζ*t) (u t)))→
      ContMDiffAt NativeSpaceModel STModel ∞ (ι∘χ) x→
      MDifferentiableAt STModel RModel d r→(0:ℝ)<(mfderiv STModel RModel d r (H.timeDirection r) : ℝ)→
      0<ζ*fderiv ℝ (d∘j) z (eAxis 0)→((d∘(ι∘χ))=ᶠ[𝓝 x] fun _=>0)→
      ∃k:ℝ,0<k ∧ (fderiv ℝ (fun v:SpaceModel=>e (H.actualOrbitProjection (f v))) x).det=
        k*(fderiv ℝ ((B'.chart p)∘χ) x).det:=by
  classical
  intro N Q
  letI :ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI :IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  intro s ss si proj fl e es ei sign j χ f h x ζ u d p r z hz hs hc hd js ij fs ex old ref uz du act gs ds ob pr level
  let a:=P.anchor p;let c:=extChartAt STModel a;let T:=chartForward a r (H.T r)
  let W:=writtenTime H.timeDirection a (c r)
  let D:=fderiv ℝ (c∘j) z;let G:=fderiv ℝ (c∘ι∘χ) x
  let clock:=fun y:SpaceModel=>(s.symm (f y)).1
  let b:=fun y:SpaceModel=>e (H.actualOrbitProjection (f y))
  let V:=fderiv ℝ (fun y:SpaceModel=>c (s (clock x,e.symm y)).val) (b x)
  have oldx: r=j z:=by
    have q:= old.self_of_nhds
    change ι (χ x)=j (restTimeWrittenSlice (h x) x) at q
    rwa [hz] at q
  have ff:(f x).val=r:=ref.self_of_nhds.trans oldx.symm
  have ax:r∈c.source:=P.ambient p p (B.memSource p)
  have axj:j z∈c.source:=oldx ▸ ax
  have axf:(f x).val∈c.source:=ff.symm ▸ ax
  have jc:ContMDiffAt STModel NativeSpaceTimeModel ∞ c (j z):=contMDiffAt_extChartAt'
    (by simpa only [c,extChartAt_source] using axj)
  have jdiff:DifferentiableAt ℝ (c∘j) z:=(contMDiffAt_iff_contDiffAt.mp (jc.comp _ js)).differentiableAt (by simp)
  have inj:Injective D:=by
    have m:=mfderiv_comp z (jc.mdifferentiableAt (by simp)) (js.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at m
    intro v w eq
    apply ij
    change fderiv ℝ (c∘j) z v=fderiv ℝ (c∘j) z w at eq
    rw [m] at eq
    have back:=congrArg (mfderiv NativeSpaceTimeModel STModel c.symm (c (j z))) eq
    have left := physicalTangent_chart_right_inverse_at_source a (j z) axj (mfderiv NativeSpaceTimeModel STModel j z v)
    have right := physicalTangent_chart_right_inverse_at_source a (j z) axj (mfderiv NativeSpaceTimeModel STModel j z w)
    exact left.symm.trans (back.trans right)
  have slope(v:SpaceModel):G v=(fderiv ℝ h x v) • D (eAxis 0)+D (restSpatialToSpaceTime v):=by
    let b':=fun y:SpaceModel=>restTimeWrittenSlice (h y) y
    have g:HasFDerivAt b' ((fderiv ℝ h x).smulRight (eAxis 0)+restSpatialToSpaceTime) x:=
      (hs.hasFDerivAt.smul_const (eAxis 0)).add restSpatialToSpaceTime.hasFDerivAt
    have vv:b' x=z:=by change restTimeWrittenSlice (h x) x=_;rw [hz]
    have near:c∘ι∘χ=ᶠ[𝓝 x] (c∘j)∘b':=old.fun_comp c
    change fderiv ℝ (c∘ι∘χ) x v=_
    have jac : HasFDerivAt (c∘j) D (b' x) := Eq.mpr (congrArg (fun w => HasFDerivAt (c∘j) D w) vv) jdiff.hasFDerivAt
    have chain := (jac.comp x g).fderiv
    rw [near.fderiv_eq,chain]
    change D ((fderiv ℝ h x v) • eAxis 0+restSpatialToSpaceTime v)=_
    rw [map_add,map_smul]
  have drift:T=ζ • D (eAxis 0)+D (restSpatialToSpaceTime (fderiv ℝ u 0 1)):=by
    have q:=the_same_original_stationary_action_moving_the_true_material_angle_at_the_zero_time_reference_gives_the_exact_signed_killing_column_in_every_original_spacetime_chart H j x ζ u uz du js a axj act
    change chartForward a (j z) (H.T (j z))=_ at q
    rw [←oldx] at q
    exact q
  obtain ⟨columns,target⟩:=the_true_frozen_material_projection_at_any_real_old_graph_event_reads_its_genuine_stationary_product_columns_and_the_same_positive_four_volume
      H o s ss si proj fl e es ei sign f x fs ex a axf
  have fixed:fderiv ℝ (fun u:SpaceModel=>c (f u).val) x=D.comp restSpatialToSpaceTime:=by
    have n:(fun y:SpaceModel=>c (f y).val)=ᶠ[𝓝 x](c∘j)∘restTimeWrittenSlice 0:=ref.fun_comp c
    rw [n.fderiv_eq];exact (jdiff.hasFDerivAt.comp x (rest_time_written_slice_hasFDerivAt 0 x)).fderiv
  have atT : chartForward a (f x).val (H.T (f x).val)=T := congrArg (fun m:M => chartForward a m (H.T m)) ff
  have frozen(v:SpaceModel):D (restSpatialToSpaceTime v)=fderiv ℝ clock x v • T+V (fderiv ℝ b x v):=by
    have q:=columns v
    rw [fixed] at q
    change D (restSpatialToSpaceTime v)=_ • chartForward a (f x).val (H.T (f x).val)+V _ at q
    rw [atT] at q
    exact q
  have pos:0<o.sign a (c r)*(restMassActualSectionFrame T V).det:=by
    change 0<o.sign a (c (f x).val)*(restMassActualSectionFrame (chartForward a (f x).val (H.T (f x).val)) V).det at target
    rw [atT,ff] at target
    exact target
  let ℓ:=fderiv ℝ (d∘c.symm) (c r)
  have cov:=a_single_true_spacetime_defining_scalar_with_its_physical_material_and_observer_signs_gives_all_three_old_graph_conormal_rows_in_the_actual_signed_degree_anchor H d r a ax ds j z oldx.symm js (ι∘χ) x rfl gs ζ pr ob level
  have ori:=(the_actual_cooriented_old_section_chart_of_the_original_signed_degree_gives_the_true_spacetime_four_frame_of_any_parameterization_at_its_own_physical_point o B B' ι P ε sq flip coor rank χ x hc hd).1
  rw [actualSpatialJacobian,actual_spatial_transfer_det] at ori
  have fp : 0 < abs (P.futureFrameAt p (B.chart p p)).det := abs_pos.mpr (rank p _ ((B.chart p).map_source (B.memSource p)))
  have xx:=the_true_frozen_time_three_determinant_at_the_actual_event_is_a_strictly_positive_multiple_of_the_actual_future_oriented_spatial_source_jacobian
    D inj W T G V ℓ (fderiv ℝ h x) (fderiv ℝ clock x) (fderiv ℝ b x)
    ζ (o.sign a (c r)) (abs (P.futureFrameAt p (B.chart p p)).det) (fderiv ℝ ((B'.chart p)∘χ) x).det (fderiv ℝ u 0 1)
    cov.1 cov.2.1 fp slope cov.2.2 drift frozen ori pos
  exact ⟨_,xx.1,xx.2.1⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_actual_old_section_event_and_its_own_defining_scalar_give_the_full_frozen_reference_determinant_as_a_positive_multiple_of_its_native_oriented_source_Jacobian
