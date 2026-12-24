import C30RSeatEndsEachTruePhysicalStationaryReferenceBranchContributesItsOwnPositiveAngularAreaToTheSameSignedSectionTestOnEveryActualMaterialRoomR5
import C30RSeatEndsTheActualUnitBumpItsDisjointOriginalBranchReadersAndThePhysicalSignOfEveryFrozenReferenceAreAllRegisteredInTheSameOrientedAtlasesR2
open Set Filter Function MeasureTheory Topology
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic Tod3.SpinClifford
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]


/-- The common signed atlases are those of the degree-one certificate, not an
independently oriented source atlas. This records their already established
physical four-volume theorem on actual stationary representatives. -/
def OriginalR20FrameOrientationRead {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H)
    (B A:ActualSpatialMetricAtlas R.sectionSet)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel):Prop:=
    let X:=R.sectionSet; let ι:=fun z:X=>z.val.val
    ∀(j:SpaceTimeModel→M)(χ:SpaceModel→X)(f:SpaceModel→H.actualOutsideOpen)(h:SpaceModel→ℝ)(x:SpaceModel)
      (ζ:ℝ)(u:ℝ→SpaceModel),let p:=χ x;let r:=ι p;let z:=restTimeWrittenSlice 0 x
      h x=0→DifferentiableAt ℝ h x→ContinuousAt χ x→DifferentiableAt ℝ ((B.chart p)∘χ) x→
      ContMDiffAt NativeSpaceTimeModel STModel ∞ j z→Injective (mfderiv NativeSpaceTimeModel STModel j z)→
      ContMDiffAt NativeSpaceModel STModel ∞ f x→H.actualOrbitProjection (f x)∈e.source→
      ((ι∘χ)=ᶠ[𝓝 x] fun y=>j (restTimeWrittenSlice (h y) y))→
      ((fun y=>(f y).val)=ᶠ[𝓝 x] fun y=>j (restTimeWrittenSlice 0 y))→
      u 0=x→DifferentiableAt ℝ u 0→
      ((fun t:ℝ=>H.flow.eval t (j z))=ᶠ[𝓝 0] fun t=>j (restTimeWrittenSlice (ζ*t) (u t)))→
      ContMDiffAt NativeSpaceModel STModel ∞ (ι∘χ) x→
      ((∃d:M→ℝ, MDifferentiableAt STModel RModel d r ∧
         (0:ℝ)<(mfderiv STModel RModel d r (H.timeDirection r) : ℝ) ∧
         0<ζ*fderiv ℝ (d∘j) z (eAxis 0) ∧ ((d∘(ι∘χ))=ᶠ[𝓝 x] fun _=>0)) ∨
        FutureCausal H.g H.timeDirection (j z) (ζ • mfderiv NativeSpaceTimeModel STModel j z (eAxis 0)))→
      ∃k:ℝ,0<k ∧ (fderiv ℝ (fun v:SpaceModel=>e (H.actualOrbitProjection (f v))) x).det=
        k*(fderiv ℝ ((A.chart p)∘χ) x).det

/-- On the actual signed section the fixed-time density is paid by the
physical old graph, its stationary flow jet and its future normal.  A frozen
reference is compared on its germ only; no determinant sign, fixed-angle
invertibility or equality of two integrals is given as a hypothesis. -/
theorem the_genuine_material_source_chart_reads_the_signed_R20_test_from_its_original_flow_defining_germ_and_one_fixed_time_reference_on_every_bounded_measurable_piece
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {C:Type*}[TopologicalSpace C][MeasurableSpace C][BorelSpace C][ChartedSpace (ℝ×ℝ) C]:
    let X:=R.sectionSet;let Q:=OrbitSpace H.flow H.outside
    let ι:=fun p:X=>p.val.val;let π:=fun p:X=>H.actualOrbitProjection p.val
    letI:Nonempty X:=⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
    ∀(B₀ A:ActualSpatialMetricAtlas X)(e:OpenPartialHomeomorph Q SpaceModel),
    OriginalR20FrameOrientationRead R B₀ A e →
    (∀p,ContDiffOn ℝ ∞ (actualOriginalProjectionWriting A (e∘π) p)
      (actualOriginalLocalProjectionChartDomain A (π ⁻¹' e.source) p)) →
    (∀p q x,x∈(A.chart p).source∩(A.chart q).source→0<(actualSpatialJacobian (A.transition p q) (A.chart p x)).det) →
    ∀    (p:X)(c:OpenPartialHomeomorph X SpaceModel)(U:Set SpaceModel)(uo:IsOpen U)(ut:U⊆c.target)
    (ws:MapsTo c.symm U (A.chart p).source)(we:MapsTo (π∘c.symm) U e.source)
    (α:ActualOriginalAngleMetricAtlas C)(ν:Measure C)[SFinite ν]
    (areas:∀i,ν.restrict (α.chart i).source=(α.localMeasure i).restrict (α.chart i).source)
    (P:StationaryFlow C)(i j:C)(T:OpenPartialHomeomorph (ℝ×C) SpaceModel)
    (G:ℝ×C→X)(h v g:ℝ×C→ℝ)(f:SpaceModel→ℝ)(fc:Continuous f)(K:Set SpaceModel)
    (kc:IsCompact K)(kt:K⊆e.target)(off:∀y∉K,f y=0)(ψ:X→ℝ)(wm:Measurable ψ),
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
    (∀x∈U,∃(j:SpaceTimeModel→M)(ref:SpaceModel→H.actualOutsideOpen)
        (hh:SpaceModel→ℝ)(ζ:ℝ)(u:ℝ→SpaceModel),let χ:=c.symm;let z:=restTimeWrittenSlice 0 x
        hh x=0 ∧ DifferentiableAt ℝ hh x ∧ ContinuousAt χ x ∧
        DifferentiableAt ℝ ((B₀.chart (χ x))∘χ) x ∧
        ContMDiffAt NativeSpaceTimeModel STModel ∞ j z ∧ Injective (mfderiv NativeSpaceTimeModel STModel j z) ∧
        ContMDiffAt NativeSpaceModel STModel ∞ ref x ∧ H.actualOrbitProjection (ref x)∈e.source ∧
        ((ι∘χ)=ᶠ[𝓝 x] fun y=>j (restTimeWrittenSlice (hh y) y)) ∧
        ((fun y=>(ref y).val)=ᶠ[𝓝 x] fun y=>j (restTimeWrittenSlice 0 y)) ∧
        u 0=x ∧ DifferentiableAt ℝ u 0 ∧
        ((fun t:ℝ=>H.flow.eval t (j z))=ᶠ[𝓝 0] fun t=>j (restTimeWrittenSlice (ζ*t) (u t))) ∧
        ContMDiffAt NativeSpaceModel STModel ∞ (ι∘χ) x ∧
        ((∃d:M→ℝ, MDifferentiableAt STModel RModel d (ι (χ x)) ∧
         (0:ℝ)<(mfderiv STModel RModel d (ι (χ x)) (H.timeDirection (ι (χ x))) : ℝ) ∧
         0<ζ*fderiv ℝ (d∘j) z (eAxis 0) ∧ ((d∘(ι∘χ))=ᶠ[𝓝 x] fun _=>0)) ∨
        FutureCausal H.g H.timeDirection (j z) (ζ • mfderiv NativeSpaceTimeModel STModel j z (eAxis 0))) ∧
        ((fun y:SpaceModel=>F (-hw x,y))=ᶠ[𝓝 x] fun y=>e (H.actualOrbitProjection (ref y))))→
    Measurable w→IntegrableOn w Γ ((volume:Measure ℝ).prod ν)→
    IntegrableOn (fun x:SpaceModel=>α.realDensity i (D x).2*w (point x)) U volume→
      (∫z in c.source∩c ⁻¹' U,ψ z*actualOriginalProjectionLocalSignedScalar A π e f z ∂A.volume)=
        ∫s in Γ,w s ∂(volume:Measure ℝ).prod ν:=by
  classical
  intro X Q ι π
  letI:Nonempty X:=⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
  intro B₀ A e frame cd sg p c U uo ut ws we α ν νs areas P i j T G h v g f fc K kc kt off ψ wm
  intro I B D ei ej a Γ point warp hw F w iso ps cs cr ts values den data real diff port material mw iw im
  have geom(x:SpaceModel)(hx:x∈U):∃k:ℝ,0<k ∧ (fderiv ℝ (fun z:SpaceModel=>F (-hw x,z)) x).det=
                      k*(fderiv ℝ ((A.chart (c.symm x))∘c.symm) x).det:=by
    obtain ⟨J,f₀,h₀,ζ,u,old⟩:=material x hx
    obtain ⟨hzero,dh,cχ,dχ,sJ,rJ,sf,ef,oldJ,refJ,u0,du,flow,sχ,normal,fixed⟩:=old
    obtain ⟨k,kp,idk⟩:=frame J c.symm f₀ h₀ x ζ u hzero dh cχ dχ sJ rJ sf ef oldJ refJ u0 du flow sχ normal
    exact ⟨k,kp,by rw [fixed.fderiv_eq];exact idk⟩
  letI : ChartedSpace SpaceModel X:=⟨Set.range A.chart,A.chart,A.memSource,fun x=>⟨x,rfl⟩⟩
  letI : LocallyCompactSpace X:=ChartedSpace.locallyCompactSpace (H:=SpaceModel) (M:=X)
  exact the_native_signed_old_section_test_in_one_genuine_angular_room_is_its_actual_radial_screen_area_of_the_moving_reference_branch_with_its_own_height_derivative
      A π R.proper R.proper.continuous e cd sg p c U uo ut ws we α ν areas P i j T G h v g f fc K kc kt off ψ wm
      iso ps cs cr ts values den data real diff port geom mw iw im
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_material_source_chart_reads_the_signed_R20_test_from_its_original_flow_defining_germ_and_one_fixed_time_reference_on_every_bounded_measurable_piece
