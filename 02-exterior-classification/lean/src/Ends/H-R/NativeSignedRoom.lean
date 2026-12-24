import TOD6_OTHER_END_ACTUAL_C30R_THE_SINGLE_TRUE_FAR_BRANCH_GIVES_DEGREE_ONE_FOR_EVERY_COMPACT_TEST_INSIDE_ITS_OWN_PARTIAL_QUOTIENT_CHART_WITHOUT_EXTENDING_THAT_CHART_OUTSIDE_THE_REMOTE_REGION_R2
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

/-- The source chart itself is regular; the stationary projection and its moving-angle
factor need not be. Read the signed top density of the actual projection using the
metric volume of the true section. The weight can, in particular, be any member
of an atlas partition or the indicator of a measurable disjointification. -/
theorem originalSection_the_same_physical_cut_source_volume_in_an_oriented_collar_chart_reads_the_signed_jacobian_of_the_true_angular_warp_even_where_it_is_critical
    {X Q:Type*}[TopologicalSpace X][T2Space X][MeasurableSpace X][BorelSpace X]
    [Nonempty X][SecondCountableTopology X][LocallyCompactSpace X][TopologicalSpace Q]
    (A:ActualSpatialMetricAtlas X)(π:X→Q)(pp:IsProperMap π)(pc:Continuous π)
    (e:OpenPartialHomeomorph Q SpaceModel)
    (cd:∀p,ContDiffOn ℝ ∞ (actualOriginalProjectionWriting A (e ∘ π) p)
      (actualOriginalLocalProjectionChartDomain A (π ⁻¹' e.source) p))
    (sg:∀p q x,x∈(A.chart p).source∩(A.chart q).source→
      0<(actualSpatialJacobian (A.transition p q) (A.chart p x)).det)
    (p:X)(c:OpenPartialHomeomorph X SpaceModel)(U:Set SpaceModel)(uo:IsOpen U)(ut:U⊆c.target)
    (ws:MapsTo c.symm U (A.chart p).source)(we:MapsTo (π∘c.symm) U e.source)
    (b:SpaceModel→Q)(L:SpaceModel→SpaceModel)(fac:∀y∈U,π (c.symm y)=b (L y))
    (ds:∀y∈U,DifferentiableAt ℝ ((A.chart p)∘c.symm) y)
    (pos:∀y∈U,0<(fderiv ℝ ((A.chart p)∘c.symm) y).det)
    (dl:∀y∈U,DifferentiableAt ℝ L y)(db:∀y∈U,DifferentiableAt ℝ (e∘b) (L y))
    (f:SpaceModel→ℝ)(fs:Continuous f)(K:Set SpaceModel)(kc:IsCompact K)(kt:K⊆e.target)
    (off:∀y∉K,f y=0)(ψ:X→ℝ)(wm:Measurable ψ):
    (∫x in c.source∩c ⁻¹' U,ψ x*actualOriginalProjectionLocalSignedScalar A π e f x ∂A.volume)=
      ∫y in U,ψ (c.symm y)*(fderiv ℝ L y).det*
        ((fderiv ℝ (e∘b) (L y)).det*f (e (b (L y)))):=by
  classical
  let a:=A.chart p
  let S₀:=c.source∩c ⁻¹' U
  let O:=π ⁻¹' e.source
  let Φ:SpaceModel→SpaceModel:=a∘c.symm
  let P:=actualOriginalProjectionWriting A (e∘π) p
  let B:SpaceModel→SpaceModel:=e∘b
  let d:=actualOriginalProjectionLocalSignedScalar A π e f
  let W:SpaceModel→ℝ:=fun q=>actualHorizontalChartDensity (A.metric p) q*
    (ψ (a.symm q)*d (a.symm q))
  have so:IsOpen S₀:=c.continuousOn.isOpen_inter_preimage c.open_source uo
  have oo:IsOpen O:=e.open_source.preimage pc
  have ss:S₀⊆a.source:=by
    intro x hx
    have h:=ws hx.2
    rwa [c.left_inv hx.1] at h
  have cs(y:SpaceModel)(hy:y∈U):c.symm y∈S₀:=
    ⟨c.map_target (ut hy),by change c (c.symm y)∈U;rwa [c.right_inv (ut hy)]⟩
  have img:Φ '' U=a '' S₀:=by
    ext q
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨c.symm y,cs y hy,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨c x,hx.2,by change a (c.symm (c x))=a x;rw [c.left_inv hx.1]⟩
  have inj:InjOn Φ U:=by
    intro y hy z hz eq
    exact c.symm.injOn (ut hy) (ut hz) (a.injOn (ws hy) (ws hz) eq)
  have dc:Continuous d:=
    (originalSection_the_actual_local_signed_pullback_of_every_continuous_compact_top_density_in_a_true_quotient_chart_is_continuous_and_integrable_in_the_original_source_volume A π pp pc e cd sg f fs K kc kt off).1
  have mult (u v:SpaceModel→L[ℝ]SpaceModel):(u.comp v).det=u.det*v.det:=by
    change LinearMap.det (u.toLinearMap.comp v.toLinearMap)=_
    exact LinearMap.det_comp _ _
  have deriv:∀y∈U,HasFDerivWithinAt Φ (fderiv ℝ Φ y) U y:=
    fun y hy=>(ds y hy).hasFDerivAt.hasFDerivWithinAt
  have area:=(rayFlux_chart_area_change volume uo.measurableSet deriv inj W).2
  rw [img] at area
  calc
    _=∫q in a '' S₀,W q:=A.volume_chart_integral p so.measurableSet ss (fun x=>ψ x*d x) (wm.mul dc.measurable)
    _=∫y in U, |(fderiv ℝ Φ y).det| * W (Φ y):=area
    _=∫y in U,ψ (c.symm y)*(fderiv ℝ L y).det*
        ((fderiv ℝ B (L y)).det*f (B (L y))):=by
      apply setIntegral_congr_fun uo.measurableSet
      intro y hy
      let z:=c.symm y
      have ax:z∈a.source:=ws hy
      have zo:z∈O:=we hy
      have back:a.symm (Φ y)=z:=a.left_inv ax
      have src(q:X)(h:z∈(A.chart q).source):A.chart q z∈actualOriginalLocalProjectionChartDomain A O q:=
        ⟨(A.chart q).map_source h,by change (A.chart q).symm ((A.chart q) z)∈O;rwa [(A.chart q).left_inv h]⟩
      have reg(q:X)(h:z∈(A.chart q).source):DifferentiableAt ℝ (actualOriginalProjectionWriting A (e∘π) q) ((A.chart q) z):=
        ((cd q _ (src q h)).contDiffAt ((actualOriginalLocalProjectionChartDomain_open A O oo q).mem_nhds (src q h))).differentiableAt (by simp)
      have ov:z∈(A.chart p).source∩(A.chart z).source:=⟨ax,A.memSource z⟩
      have cmp:=(actualOriginalProjection_native_signed_current_on_local_overlap A (e∘π)
        (fun _:SpaceModel=>(0:Tangent)) f p z z ov (reg z (A.memSource z)) (sg p z z ov)).2
      have rd:d z=actualOriginalSignedPiolaScalar (A.metric p) P f (Φ y):=by
        change O.indicator (actualOriginalProjectionGlobalSignedScalar A (e∘π) f) z=_
        rw [indicator_of_mem zo]
        exact cmp.symm
      have den:actualHorizontalChartDensity (A.metric p) (Φ y)*d z=(fderiv ℝ P (Φ y)).det*f (P (Φ y)):=by
        rw [rd,actualOriginalSignedPiolaScalar,show (actualSpatialJacobian P (Φ y)).det=(fderiv ℝ P (Φ y)).det from actual_spatial_transfer_det _]
        have nz:actualHorizontalChartDensity (A.metric p) (Φ y)≠0:=(Real.sqrt_pos.2 (A.metricPositive p _ (a.map_source ax))).ne'
        field_simp [nz]
      have same : (P ∘ Φ) =ᶠ[𝓝 y] (B ∘ L) := by
        filter_upwards [uo.mem_nhds hy] with w hw
        change e (π (a.symm (a (c.symm w))))=e (b (L w))
        rw [a.left_inv (ws hw),fac w hw]
      have jet:(fderiv ℝ P (Φ y)).comp (fderiv ℝ Φ y)=
          (fderiv ℝ B (L y)).comp (fderiv ℝ L y):=
        (fderiv_comp y (reg p ax) (ds y hy)).symm.trans
          (same.fderiv_eq.trans (fderiv_comp y (db y hy) (dl y hy)))
      have jdet:=congrArg (fun T:SpaceModel→L[ℝ]SpaceModel=>T.det) jet
      change ((fderiv ℝ P (Φ y)).comp (fderiv ℝ Φ y)).det=((fderiv ℝ B (L y)).comp (fderiv ℝ L y)).det at jdet
      rw [mult,mult] at jdet
      have eqp:P (Φ y)=B (L y):=same.self_of_nhds
      change |(fderiv ℝ Φ y).det| *(actualHorizontalChartDensity (A.metric p) (Φ y)*
        (ψ (a.symm (Φ y))*d (a.symm (Φ y))))=ψ z*(fderiv ℝ L y).det*((fderiv ℝ B (L y)).det*f (B (L y)))
      rw [abs_of_pos (pos y hy),back]
      calc
        _=ψ z*(fderiv ℝ Φ y).det*(actualHorizontalChartDensity (A.metric p) (Φ y)*d z):=by ring
        _=ψ z*((fderiv ℝ P (Φ y)).det*(fderiv ℝ Φ y).det)*f (B (L y)):=by rw [den,eqp];ring
        _=_:=by rw [jdet];ring
end
end EMClassification
#print axioms EMClassification.originalSection_the_same_physical_cut_source_volume_in_an_oriented_collar_chart_reads_the_signed_jacobian_of_the_true_angular_warp_even_where_it_is_critical
