import C30RSeatEndsTheTrueSmoothStationaryActionReadsTheHeightDerivativeAndTheUnitReferenceTestInEachActualPairOfOriginalAngularRoomsR3
open Set Filter Function MeasureTheory Topology
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic Tod3.SpinClifford
noncomputable section
set_option autoImplicit false

/-- Local measure identity for the actual branch of b, not an inverse branch
of the possibly critical recut. The radial/angular integration domain is
the full preimage of the same Euclidean room, including arbitrary bounded
measurable weights. No signed-Jacobian equalities or coordinate changes of
measure are postulated: the two physical inputs are the native coorientation
of the old graph and the isometries of its own screen. -/
theorem the_native_signed_old_section_test_in_one_genuine_angular_room_is_its_actual_radial_screen_area_of_the_moving_reference_branch_with_its_own_height_derivative
    {X Q C:Type*}[TopologicalSpace X][T2Space X][MeasurableSpace X][BorelSpace X][Nonempty X]
    [SecondCountableTopology X][LocallyCompactSpace X][TopologicalSpace Q]
    [TopologicalSpace C][MeasurableSpace C][BorelSpace C][ChartedSpace (ℝ×ℝ) C]
    (A:ActualSpatialMetricAtlas X)(π:X→Q)(pp:IsProperMap π)(pc:Continuous π)
    (e:OpenPartialHomeomorph Q SpaceModel)
    (cd:∀p,ContDiffOn ℝ ∞ (actualOriginalProjectionWriting A (e∘π) p)
      (actualOriginalLocalProjectionChartDomain A (π ⁻¹' e.source) p))
    (sg:∀p q x,x∈(A.chart p).source∩(A.chart q).source→0<(actualSpatialJacobian (A.transition p q) (A.chart p x)).det)
    (p:X)(c:OpenPartialHomeomorph X SpaceModel)(U:Set SpaceModel)(uo:IsOpen U)(ut:U⊆c.target)
    (ws:MapsTo c.symm U (A.chart p).source)(we:MapsTo (π∘c.symm) U e.source)
    (α:ActualOriginalAngleMetricAtlas C)(ν:Measure C)[SFinite ν]
    (areas:∀i,ν.restrict (α.chart i).source=(α.localMeasure i).restrict (α.chart i).source)
    (P:StationaryFlow C)(i j:C)(T:OpenPartialHomeomorph (ℝ×C) SpaceModel)
    (G:ℝ×C→X)(h v g:ℝ×C→ℝ)(f:SpaceModel→ℝ)(fc:Continuous f)(K:Set SpaceModel)
    (kc:IsCompact K)(kt:K⊆e.target)(off:∀y∉K,f y=0)(ψ:X→ℝ)(wm:Measurable ψ):
    let I:=𝓘(ℝ,ℝ×ℝ);let B:=𝓘(ℝ,LabelPlane);let D:=physicalDegreeRadiusAngleLinear
    let ei:=α.chart i;let ej:=α.chart j;let a:=originalEndTrueAngularProductRoom α i
    let Γ:=a.source∩a ⁻¹' U;let point:=fun x:SpaceModel=>((D x).1,ei.symm (D x).2)
    let warp:=fun z:ℝ×C=>(z.1,P.eval (-h z) z.2)
    let hw:=h∘point;let F:=fun z:ℝ×SpaceModel=>T ((D z.2).1,P.eval z.1 (point z.2).2)
    let w:=fun z:ℝ×C=>ψ (G z)*((1-v z)*g (warp z))
    (∀t,∃φ:C≃ₜC,(∀y,φ y=P.eval t y) ∧ α.Isometry φ)→
    ContMDiff (RModel.prod I) I ∞ (fun z:ℝ×C=>P.eval z.1 z.2)→
    (∀k,ContMDiffOn I B ∞ (α.chart k) (α.chart k).source)→
    (∀k,ContMDiffOn B I ∞ (α.chart k).symm (α.chart k).target)→
    ContDiffOn ℝ ∞ (fun z=>T ((originalEndTrueAngularProductRoom α j).symm z))
      (((originalEndTrueAngularProductRoom α j).symm.trans T).source)→
    (∀u∈T.source,g u=|(fderiv ℝ (fun z=>T ((originalEndTrueAngularProductRoom α j).symm z))
        (originalEndTrueAngularProductRoom α j u)).det| * f (T u)/α.realDensity j (ej u.2))→
    (∀y∈ej.target,0<α.realDensity j y)→
    (∀x∈U,(D x).2∈ei.target ∧ (warp (point x)).2∈ej.source ∧ warp (point x)∈T.source)→
    (∀x∈U,G (point x)=c.symm x ∧ e (π (c.symm x))=T (warp (point x)))→
    (∀x∈U,DifferentiableAt ℝ ((A.chart p)∘c.symm) x ∧ DifferentiableAt ℝ hw x)→
    (∀x∈U,HasDerivAt (fun t:ℝ=>h ((point x).1,P.eval t (point x).2)) (v (point x)) 0)→
    (∀x∈U,∃k:ℝ,0<k ∧ (fderiv ℝ (fun z:SpaceModel=>F (-hw x,z)) x).det=
                      k*(fderiv ℝ ((A.chart (c.symm x))∘c.symm) x).det)→
    Measurable w→IntegrableOn w Γ ((volume:Measure ℝ).prod ν)→
    IntegrableOn (fun x:SpaceModel=>α.realDensity i (D x).2*w (point x)) U volume→
      (∫z in c.source∩c ⁻¹' U,ψ z*actualOriginalProjectionLocalSignedScalar A π e f z ∂A.volume)=
        ∫s in Γ,w s ∂(volume:Measure ℝ).prod ν:=by
  classical
  intro I B D ei ej a Γ point warp hw F w iso ps cs cr ts values den data real diff port geom mw iw im
  let orb:=fun (x:SpaceModel)(s:ℝ)=>D.symm ((D x).1,ei (P.eval s (point x).2))
  let Y:=fun x:SpaceModel=>deriv (orb x) 0
  have jet(x:SpaceModel)(hx:x∈U):DifferentiableAt ℝ F (-hw x,x) ∧ (orb x 0=x) ∧
      HasDerivAt (orb x) (Y x) 0 ∧
      ((fun s:ℝ=>F (-hw x+s,x))=ᶠ[𝓝 0] fun s:ℝ=>F (-hw x,orb x s)) ∧
      HasDerivAt (fun s:ℝ=>h ((point x).1,P.eval s (point x).2)) (fderiv ℝ hw x (Y x)) 0:=
    a_native_moving_angular_chart_of_the_true_material_stationary_action_produces_the_two_actual_time_derivatives_and_the_germ_used_in_the_signed_angular_test α P i j T h x ps cs cr ts (data x hx).1 (data x hx).2.1 (data x hx).2.2 (diff x hx).2
  have native:=the_actual_native_signed_degree_current_in_any_parameter_room_of_the_same_end_uses_the_absolute_stationary_reference_price_and_the_exact_signed_angular_clock_correction
    A π pp pc e cd sg p c U uo ut ws we F hw Y orb (fun x hx=>(real x hx).2) (fun x hx=>(diff x hx).1) (fun x hx=>(diff x hx).2)
    (fun x hx=>(jet x hx).1) (fun x hx=>(jet x hx).2.1) (fun x hx=>(jet x hx).2.2.1) (fun x hx=>(jet x hx).2.2.2.1) geom f fc K kc kt off ψ wm
  have gm:IsOpen Γ:=a.continuousOn.isOpen_inter_preimage a.open_source uo
  have sdom(z:ℝ×C)(hz:z∈Γ):z.2∈ei.source:=by
    have q:=hz.1
    simpa [a,originalEndTrueAngularProductRoom,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.prod_source,ei] using q
  have rdom(r:ℝ)(y:C)(hy:y∈ei.source):(r,y)∈Γ↔originalEndRadiusAngleRead.symm (r,ei y)∈U:=by
    have q:(r,y)∈a.source:=by simpa [a,originalEndTrueAngularProductRoom,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.prod_source,ei] using hy
    change ((r,y)∈a.source ∧ a (r,y)∈U)↔_
    exact and_iff_right q
  let price:=fun x:SpaceModel=>α.realDensity i (D x).2*w (point x)
  have product:=(originalEnd_the_physical_product_of_radial_measure_and_the_true_label_area_has_the_exact_signed_native_three_coordinate_integral_on_every_measurable_working_piece
     α ν areas i Γ gm.measurableSet U uo.measurableSet sdom (fun x hx=>(data x hx).1) rdom w mw iw price im (fun _ _=>rfl))
  calc
    _=_:=native
    _=∫x in U,price x:=by
      apply setIntegral_congr_fun uo.measurableSet
      intro x hx
      obtain ⟨φ,reads,isoφ⟩:=iso (-hw x)
      have target:φ (point x).2∈ej.source:=by rw [reads];exact (data x hx).2.1
      have good:((D x).1,φ (point x).2)∈T.source:=by rw [reads];exact (data x hx).2.2
      have z:=every_fixed_material_translation_of_the_same_original_reference_inverse_has_exactly_the_true_density_read_by_the_source_screen_times_the_translated_reference_test
        α φ isoφ i j T g f values ts x (data x hx).1 target good (den _ (ej.map_source target))
      have rate:fderiv ℝ hw x (Y x)=v (point x):=((jet x hx).2.2.2.2).unique (port x hx)
      have abs:|(fderiv ℝ (fun y:SpaceModel=>F (-hw x,y)) x).det| * f (F (-hw x,x))=α.realDensity i (D x).2*g (warp (point x)):=by
        rw [show warp (point x)=((D x).1,P.eval (-hw x) (point x).2) from rfl]
        have coord(y:SpaceModel):physicalDegreeRadiusAngleLinear y=originalEndRadiusAngleRead y:=rfl
        simpa only [F,point,D,ei,reads,coord] using z
      change ψ (c.symm x)*(1-fderiv ℝ hw x (Y x))*(|(fderiv ℝ (fun y:SpaceModel=>F (-hw x,y)) x).det| * f (F (-hw x,x)))=
        α.realDensity i (D x).2*(ψ (G (point x))*((1-v (point x))*g (warp (point x))))
      rw [abs,rate,(real x hx).1];ring
    _=_:=product.symm

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_native_signed_old_section_test_in_one_genuine_angular_room_is_its_actual_radial_screen_area_of_the_moving_reference_branch_with_its_own_height_derivative
