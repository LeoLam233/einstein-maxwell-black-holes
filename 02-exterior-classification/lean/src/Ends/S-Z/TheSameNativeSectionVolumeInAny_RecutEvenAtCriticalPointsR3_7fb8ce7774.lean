import C30RSeatEndsTheActualRadiusPreservingStationaryRecutHasItsTrueSignedJacobianOneMinusTheHeightDerivativeAtEveryPointEvenIfTheAngularMapIsCriticalR2
open Set Filter Function Matrix Metric
open scoped Topology Manifold ContDiff BigOperators Matrix
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4 Tod3.RestHarmonic Tod3.SpinClifford MeasureTheory
noncomputable section
set_option autoImplicit false

/-- The actual signed test of the original section in a material collar
room does not need a preferred handedness on its angular chart.
The coefficient k is the positive *same-event* ratio of the stationary
frozen three-frame to the native section coordinates at that point.
The old section and its orbit projection may have critical angular
recuts; neither a change of variables by that recut nor its inverse is
used. Measurable weights allow disjoint angular partitions. -/
theorem the_actual_native_signed_degree_current_in_any_parameter_room_of_the_same_end_uses_the_absolute_stationary_reference_price_and_the_exact_signed_angular_clock_correction
    {X Q:Type*}[TopologicalSpace X][T2Space X][MeasurableSpace X][BorelSpace X]
    [Nonempty X][SecondCountableTopology X][LocallyCompactSpace X][TopologicalSpace Q]
    (A:ActualSpatialMetricAtlas X)(π:X→Q)(pp:IsProperMap π)(pc:Continuous π)
    (e:OpenPartialHomeomorph Q SpaceModel)
    (cd:∀p,ContDiffOn ℝ ∞ (actualOriginalProjectionWriting A (e∘π) p)
      (actualOriginalLocalProjectionChartDomain A (π ⁻¹' e.source) p))
    (sg:∀p q x,x∈(A.chart p).source∩(A.chart q).source→
      0<(actualSpatialJacobian (A.transition p q) (A.chart p x)).det)
    (p:X)(c:OpenPartialHomeomorph X SpaceModel)(U:Set SpaceModel)(uo:IsOpen U)(ut:U⊆c.target)
    (ws:MapsTo c.symm U (A.chart p).source)(we:MapsTo (π∘c.symm) U e.source)
    (F:ℝ×SpaceModel→SpaceModel)(h:SpaceModel→ℝ)(Y:SpaceModel→SpaceModel)
    (orb:SpaceModel→ℝ→SpaceModel)
    (fac:∀x∈U,e (π (c.symm x))=F (-h x,x))
    (ds:∀x∈U,DifferentiableAt ℝ ((A.chart p)∘c.symm) x)
    (hs:∀x∈U,DifferentiableAt ℝ h x)(fs:∀x∈U,DifferentiableAt ℝ F (-h x,x))
    (id₀:∀x∈U,orb x 0=x)(dir:∀x∈U,HasDerivAt (orb x) (Y x) 0)
    (group:∀x∈U,(fun s:ℝ=>F (-h x+s,x))=ᶠ[𝓝 0] fun s:ℝ=>F (-h x,orb x s))
    (geom:∀x∈U,∃k:ℝ,0<k ∧ (fderiv ℝ (fun z:SpaceModel=>F (-h x,z)) x).det=
           k*(fderiv ℝ ((A.chart (c.symm x))∘c.symm) x).det)
    (f:SpaceModel→ℝ)(fc:Continuous f)(K:Set SpaceModel)(kc:IsCompact K)(kt:K⊆e.target)
    (off:∀y∉K,f y=0)(ψ:X→ℝ)(wm:Measurable ψ):
    (∫z in c.source∩c ⁻¹' U,ψ z*actualOriginalProjectionLocalSignedScalar A π e f z ∂A.volume)=
      ∫x in U,ψ (c.symm x)*(1-fderiv ℝ h x (Y x))*
        (|(fderiv ℝ (fun z:SpaceModel=>F (-h x,z)) x).det| *f (F (-h x,x))):=by
  classical
  let a:=A.chart p
  let S₀:=c.source∩c ⁻¹' U
  let O:=π ⁻¹' e.source
  let Φ:SpaceModel→SpaceModel:=a∘c.symm
  let P:=actualOriginalProjectionWriting A (e∘π) p
  let moving:=fun z:SpaceModel=>F (-h z,z)
  let d:=actualOriginalProjectionLocalSignedScalar A π e f
  let W:SpaceModel→ℝ:=fun q=>actualHorizontalChartDensity (A.metric p) q*(ψ (a.symm q)*d (a.symm q))
  have so:IsOpen S₀:=c.continuousOn.isOpen_inter_preimage c.open_source uo
  have oo:IsOpen O:=e.open_source.preimage pc
  have ss:S₀⊆a.source:=by intro x hx;have v:=ws hx.2;rwa [c.left_inv hx.1] at v
  have cs(y:SpaceModel)(hy:y∈U):c.symm y∈S₀:=
    ⟨c.map_target (ut hy),by change c (c.symm y)∈U;rwa [c.right_inv (ut hy)]⟩
  have img:Φ '' U=a '' S₀:=by
    ext q
    constructor
    · rintro ⟨y,hy,rfl⟩;exact ⟨c.symm y,cs y hy,rfl⟩
    · rintro ⟨x,hx,rfl⟩;exact ⟨c x,hx.2,by change a (c.symm (c x))=_;rw [c.left_inv hx.1]⟩
  have inj:InjOn Φ U:=by
    intro x hx y hy eq
    exact c.symm.injOn (ut hx) (ut hy) (a.injOn (ws hx) (ws hy) eq)
  have dc:Continuous d:=
    (originalSection_the_actual_local_signed_pullback_of_every_continuous_compact_top_density_in_a_true_quotient_chart_is_continuous_and_integrable_in_the_original_source_volume A π pp pc e cd sg f fc K kc kt off).1
  have mult (u v:SpaceModel→L[ℝ]SpaceModel):(u.comp v).det=u.det*v.det:=by
    change LinearMap.det (u.toLinearMap.comp v.toLinearMap)=_;exact LinearMap.det_comp _ _
  have deriv:∀y∈U,HasFDerivWithinAt Φ (fderiv ℝ Φ y) U y:=fun y hy=>(ds y hy).hasFDerivAt.hasFDerivWithinAt
  have area:=(rayFlux_chart_area_change volume uo.measurableSet deriv inj W).2
  rw [img] at area
  calc
    _=∫q in a '' S₀,W q:=A.volume_chart_integral p so.measurableSet ss (fun x=>ψ x*d x) (wm.mul dc.measurable)
    _=∫y in U,|(fderiv ℝ Φ y).det| *W (Φ y):=area
    _=_:=by
      apply setIntegral_congr_fun uo.measurableSet
      intro y hy
      let z:=c.symm y
      have ax:z∈a.source:=ws hy
      have zo:z∈O:=we hy
      have back:a.symm (Φ y)=z:=a.left_inv ax
      have src(q:X)(hz:z∈(A.chart q).source):A.chart q z∈actualOriginalLocalProjectionChartDomain A O q:=
        ⟨(A.chart q).map_source hz,by change (A.chart q).symm ((A.chart q) z)∈O;rwa [(A.chart q).left_inv hz]⟩
      have reg(q:X)(hz:z∈(A.chart q).source):DifferentiableAt ℝ (actualOriginalProjectionWriting A (e∘π) q) ((A.chart q) z):=
        ((cd q _ (src q hz)).contDiffAt ((actualOriginalLocalProjectionChartDomain_open A O oo q).mem_nhds (src q hz))).differentiableAt (by simp)
      have ov:z∈(A.chart p).source∩(A.chart z).source:=⟨ax,A.memSource z⟩
      have cmp:=(actualOriginalProjection_native_signed_current_on_local_overlap A (e∘π)
        (fun _:SpaceModel=>(0:Tangent)) f p z z ov (reg z (A.memSource z)) (sg p z z ov)).2
      have rd:d z=actualOriginalSignedPiolaScalar (A.metric p) P f (Φ y):=by
        change O.indicator (actualOriginalProjectionGlobalSignedScalar A (e∘π) f) z=_
        rw [indicator_of_mem zo];exact cmp.symm
      have den:actualHorizontalChartDensity (A.metric p) (Φ y)*d z=(fderiv ℝ P (Φ y)).det*f (P (Φ y)):=by
        rw [rd,actualOriginalSignedPiolaScalar,show (actualSpatialJacobian P (Φ y)).det=(fderiv ℝ P (Φ y)).det from actual_spatial_transfer_det _]
        have nz:actualHorizontalChartDensity (A.metric p) (Φ y)≠0:=(Real.sqrt_pos.2 (A.metricPositive p _ (a.map_source ax))).ne'
        field_simp [nz]
      have same:P∘Φ=ᶠ[𝓝 y] moving:=by
        filter_upwards [uo.mem_nhds hy] with w hw
        change e (π (a.symm (a (c.symm w))))=F (-h w,w)
        rw [a.left_inv (ws hw),fac w hw]
      let frozen:=fun v:SpaceModel=>F (-h y,v)
      let dsource:=(fderiv ℝ Φ y).det
      let dproj:=(fderiv ℝ P (Φ y)).det
      let dfreeze:=(fderiv ℝ frozen y).det
      let t:=1-fderiv ℝ h y (Y y)
      have mjet:=the_actual_signed_jacobian_after_the_true_height_dependent_material_translation_is_its_frozen_time_signed_jacobian_times_one_minus_the_original_directional_height_derivative
        F h y (orb y) (Y y) (id₀ y hy) (dir y hy) (hs y hy) (fs y hy) (group y hy)
      have jet:dproj*dsource=t*dfreeze:=by
        change (fderiv ℝ P (Φ y)).det*(fderiv ℝ Φ y).det=_
        rw [←mult,←fderiv_comp y (reg p ax) (ds y hy),same.fderiv_eq]
        exact mjet.2
      let tr:=A.transition p z
      have ch:(A.chart z)∘c.symm=ᶠ[𝓝 y] tr∘Φ:=by
        filter_upwards [uo.mem_nhds hy] with w hw
        exact (A.transition_reads (q:=z) (ws hw)).symm
      have ct:(fderiv ℝ ((A.chart z)∘c.symm) y).det=(fderiv ℝ tr (Φ y)).det*dsource:=by
        have dtr:DifferentiableAt ℝ tr (Φ y):=A.transitionDiff p z z ov
        have dΦ:DifferentiableAt ℝ Φ y:=ds y hy
        rw [ch.fderiv_eq,fderiv_comp y dtr dΦ,mult]
      have trpos:0<(fderiv ℝ tr (Φ y)).det:=by
        rw [←actual_spatial_transfer_det];exact sg p z z ov
      obtain ⟨k,kp,ko⟩:=geom y hy
      change dfreeze=k*(fderiv ℝ ((A.chart z)∘c.symm) y).det at ko
      let k':=k*(fderiv ℝ tr (Φ y)).det
      have kp':0<k':=mul_pos kp trpos
      have norm:dfreeze=k'*dsource:=by rw [ko,ct];exact (mul_assoc _ _ _).symm
      have jd:|dsource| *dproj=t*|dfreeze|:=by
        by_cases dx:dsource=0
        · rw [norm,dx,mul_zero,abs_zero,zero_mul,mul_zero]
        · have cancel:dproj=t*k':=by
            apply mul_right_cancel₀ dx
            calc
              dproj*dsource=t*dfreeze:=jet
              _=t*(k'*dsource):=congrArg (fun u:ℝ=>t*u) norm
              _=(t*k')*dsource:=(mul_assoc _ _ _).symm
          rw [norm,abs_mul,abs_of_pos kp',cancel]
          ring
      have val:P (Φ y)=moving y:=same.self_of_nhds
      change |dsource| *(actualHorizontalChartDensity (A.metric p) (Φ y)*
        (ψ (a.symm (Φ y))*d (a.symm (Φ y))))=ψ z*t*(|dfreeze| *f (moving y))
      rw [back]
      calc
        _=ψ z*|dsource| *(actualHorizontalChartDensity (A.metric p) (Φ y)*d z):=by ring
        _=ψ z*(|dsource| *dproj)*f (moving y):=by rw [den,val];ring
        _=_:=by rw [jd];ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_native_signed_degree_current_in_any_parameter_room_of_the_same_end_uses_the_absolute_stationary_reference_price_and_the_exact_signed_angular_clock_correction
