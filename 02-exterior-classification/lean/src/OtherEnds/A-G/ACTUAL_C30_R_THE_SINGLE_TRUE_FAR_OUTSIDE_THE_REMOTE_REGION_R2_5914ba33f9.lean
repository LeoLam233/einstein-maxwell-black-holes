import TOD6_OTHER_END_ACTUAL_C30R_THE_TRUE_PROPER_SECTION_PROJECTION_PRODUCES_THE_COMPACT_SUPPORT_CONTINUITY_AND_INTEGRABILITY_OF_EVERY_LOCAL_SIGNED_TOP_FORM_TEST_IN_THE_REAL_SOURCE_VOLUME_R3
import TOD4_CORNER_ACTUAL_S1_SIGNED_SINGLE_FAR_BRANCH_VALUE_R5
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod4 Tod3.SpinClifford Tod3.RestHarmonic Matrix MeasureTheory
open scoped BigOperators

/-- Calibrate the signed current without making the far coordinate reader
continuous or smooth outside the actual orbit patch. In particular the inverse
image used for the uniqueness of this branch excludes every off-patch point. -/
theorem originalSection_one_genuine_positive_far_branch_evaluates_every_compact_top_test_in_its_own_partial_orbit_chart
    {X Q:Type*}[TopologicalSpace X][T2Space X][MeasurableSpace X][BorelSpace X]
    [Nonempty X][SecondCountableTopology X][LocallyCompactSpace X][TopologicalSpace Q]
    (A:ActualSpatialMetricAtlas X)(π:X→Q)(pp:IsProperMap π)(pc:Continuous π)
    (e:OpenPartialHomeomorph Q SpaceModel)
    (cd:∀p,ContDiffOn ℝ ∞ (actualOriginalProjectionWriting A (e ∘ π) p)
      (actualOriginalLocalProjectionChartDomain A (π ⁻¹' e.source) p))
    (sg:∀p q x,x∈(A.chart p).source∩(A.chart q).source→0<(actualSpatialJacobian (A.transition p q) (A.chart p x)).det)
    (p:X)(U:Set SpaceModel)(uo:IsOpen U)(ut:U⊆e.target):
    let M₀:=π ⁻¹' (e.source ∩ e ⁻¹' U)
    M₀⊆(A.chart p).source→InjOn (e∘π) M₀→U⊆(e∘π) '' M₀→
    (∀z∈(A.chart p) '' M₀,0<(actualSpatialJacobian (actualOriginalProjectionWriting A (e∘π) p) z).det)→
    ∀(f:SpaceModel→ℝ)(K:Set SpaceModel),ContDiff ℝ ∞ f→IsCompact K→K⊆U→(∀z∉K,f z=0)→
    (∫x,actualOriginalProjectionLocalSignedScalar A π e f x ∂A.volume)=∫z,f z:=by
  classical
  intro M₀ small inj onto positive f K fs kc ku off
  let a:=A.chart p
  let O:=π ⁻¹' e.source
  let Y:=a '' M₀
  let P:=actualOriginalProjectionWriting A (e∘π) p
  let d:=actualOriginalProjectionLocalSignedScalar A π e f
  have moo:IsOpen M₀:=(e.continuousOn.isOpen_inter_preimage e.open_source uo).preimage pc
  have oo:IsOpen O:=e.open_source.preimage pc
  have mo:M₀⊆O:=fun _ h=>h.1
  have belong(y:SpaceModel):y∈Y↔y∈a.target∧a.symm y∈M₀:=by
    constructor
    · rintro ⟨w,wm,rfl⟩
      exact ⟨a.map_source (small wm),by rwa [a.left_inv (small wm)]⟩
    · rintro ⟨yt,ym⟩
      exact ⟨a.symm y,ym,a.right_inv yt⟩
  have yo:IsOpen Y:=by
    have eq:Y=a.target∩a.symm ⁻¹' M₀:=Set.ext belong
    rw [eq]
    exact a.symm.continuousOn.isOpen_inter_preimage a.open_target moo
  have DC:Continuous d:=
    (originalSection_the_actual_local_signed_pullback_of_every_continuous_compact_top_density_in_a_true_quotient_chart_is_continuous_and_integrable_in_the_original_source_volume A π pp pc e cd sg f fs.continuous K kc (ku.trans ut) off).1
  have far(x:X)(xm:x∉M₀):d x=0:=by
    by_cases xo:x∈O
    · have notU:e (π x)∉U:=fun h=>xm ⟨xo,h⟩
      have atX:actualOriginalProjectionWriting A (e∘π) x (A.chart x x)=e (π x):=by
        change e (π ((A.chart x).symm ((A.chart x) x)))=_
        rw [(A.chart x).left_inv (A.memSource x)]
      change O.indicator (actualOriginalProjectionGlobalSignedScalar A (e∘π) f) x=0
      rw [indicator_of_mem xo]
      unfold actualOriginalProjectionGlobalSignedScalar actualOriginalSignedPiolaScalar
      rw [atX,off _ (fun h=>notU (ku h)),mul_zero,zero_div]
    · exact indicator_of_notMem xo _
  have restrict:M₀.indicator d=d:=by
    funext x
    by_cases h:x∈M₀
    · exact indicator_of_mem h d
    · rw [indicator_of_notMem h,far x h]
  have ySource(y:SpaceModel)(hy:y∈Y):y∈actualOriginalLocalProjectionChartDomain A O p:=
    ⟨((belong _).mp hy).1,mo ((belong _).mp hy).2⟩
  have ydiff(y:SpaceModel)(hy:y∈Y):DifferentiableAt ℝ P y:=
    ((cd p y (ySource y hy)).contDiffAt ((actualOriginalLocalProjectionChartDomain_open A O oo p).mem_nhds (ySource y hy))).differentiableAt (by simp)
  have identity:EqOn (fun y=>actualHorizontalChartDensity (A.metric p) y*d (a.symm y))
      (fun y=>(actualSpatialJacobian P y).det * f (P y)) Y:=by
    intro y hy
    obtain ⟨yt,ym⟩:=(belong _).mp hy
    let x:=a.symm y
    have xo:x∈O:=mo ym
    have xw:a x=y:=a.right_inv yt
    have ax:x∈a.source:=a.map_target yt
    have hq:(A.chart x x)∈actualOriginalLocalProjectionChartDomain A O x:=
      ⟨(A.chart x).map_source (A.memSource x),by change (A.chart x).symm (A.chart x x)∈O;rwa [(A.chart x).left_inv (A.memSource x)]⟩
    have dy:=((cd x _ hq).contDiffAt ((actualOriginalLocalProjectionChartDomain_open A O oo x).mem_nhds hq)).differentiableAt (by simp)
    have pair:x∈(A.chart p).source∩(A.chart x).source:=⟨ax,A.memSource x⟩
    have same:=(actualOriginalProjection_native_signed_current_on_local_overlap A (e∘π)
      (fun _:SpaceModel=>(0:Tangent)) f p x x pair dy (sg p x x pair)).2
    have dRead:d x=actualOriginalSignedPiolaScalar (A.metric p) P f y:=by
      change O.indicator (actualOriginalProjectionGlobalSignedScalar A (e∘π) f) x=_
      rw [indicator_of_mem xo,←xw]
      exact same.symm
    change actualHorizontalChartDensity (A.metric p) y*d x=(actualSpatialJacobian P y).det * f (P y)
    rw [dRead,actualOriginalSignedPiolaScalar]
    have nz:actualHorizontalChartDensity (A.metric p) y≠0:=(Real.sqrt_pos.2 (A.metricPositive p y yt)).ne'
    field_simp [nz]
  have pinj:InjOn P Y:=by
    rintro _ ⟨x,xm,rfl⟩ _ ⟨z,zm,rfl⟩ eq
    change (e∘π) (a.symm (a x))=(e∘π) (a.symm (a z)) at eq
    rw [a.left_inv (small xm),a.left_inv (small zm)] at eq
    rw [inj xm zm eq]
  have rangeP:P '' Y=U:=by
    ext y
    constructor
    · rintro ⟨_,⟨x,xm,rfl⟩,rfl⟩
      change e (π (a.symm (a x)))∈U
      rw [a.left_inv (small xm)]
      exact xm.2
    · intro yu
      obtain ⟨x,xm,eq⟩:=onto yu
      exact ⟨a x,⟨x,xm,rfl⟩,by change (e∘π) (a.symm (a x))=y;rwa [a.left_inv (small xm)]⟩
  have deriv:∀x∈Y,HasFDerivWithinAt P (fderiv ℝ P x) Y x:=fun x hx=>(ydiff x hx).hasFDerivAt.hasFDerivWithinAt
  have area:=(rayFlux_chart_area_change volume yo.measurableSet deriv pinj f).2
  rw [rangeP] at area
  calc
    _=∫x in M₀,d x ∂A.volume:=by rw [←integral_indicator moo.measurableSet,restrict]
    _=∫y in Y,actualHorizontalChartDensity (A.metric p) y*d (a.symm y):=
      A.volume_chart_integral p moo.measurableSet small d DC.measurable
    _=∫y in Y,(actualSpatialJacobian P y).det * f (P y):=setIntegral_congr_fun yo.measurableSet identity
    _=∫y in Y,|(fderiv ℝ P y).det| * f (P y):=by
      apply setIntegral_congr_fun yo.measurableSet
      intro y hy
      have ej:(actualSpatialJacobian P y).det=(fderiv ℝ P y).det:=actual_spatial_transfer_det _
      change (actualSpatialJacobian P y).det * f (P y)=|(fderiv ℝ P y).det| * f (P y)
      rw [←ej,abs_of_pos (positive y hy)]
    _=∫y in U,f y:=area.symm
    _=∫y,f y:=by
      rw [←integral_indicator uo.measurableSet]
      congr 1
      funext y
      by_cases yu:y∈U
      · exact indicator_of_mem yu f
      · rw [indicator_of_notMem yu,off _ (fun yk=>yu (ku yk))]
end
end EMClassification
#print axioms EMClassification.originalSection_one_genuine_positive_far_branch_evaluates_every_compact_top_test_in_its_own_partial_orbit_chart
