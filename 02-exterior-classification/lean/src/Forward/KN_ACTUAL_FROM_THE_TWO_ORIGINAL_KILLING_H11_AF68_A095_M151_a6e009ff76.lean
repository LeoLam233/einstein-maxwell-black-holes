import TOD2_C30R_ACTUAL_THE_TWO_REAL_SLICES_PRODUCE_ONE_GENUINE_HODGE_ORIENTED_DIRAC_METRIC_ATLAS_WITH_ITS_TRUE_GLOBAL_MAXWELL_AND_CURVATURE_CURRENTS_H798824BFFA_M117
import TOD2_FORWARD_KN_ACTUAL_THE_RAW_SPACELIKE_MAXIMAL_ERNST_ROOM_FILLS_THE_NATIVE_POINTWISE_GAUSS_AND_PAIRED_DIRAC_BOOK_OF_THE_REAL_GLOBAL_METRIC_AND_CURRENTS_WITH_REGISTERED_FIELD_GERMS_M146
import TOD2_FORWARD_KN_ACTUAL_THE_TWIST_FREE_SECOND_PROJECTIVE_POTENTIAL_OF_THE_ONE_ORIGINAL_HORIZONTAL_SECTION_IS_A_SINGLE_ORBIT_FUNCTION_READ_IN_EV_H0E44174539_M114
import integration_tod3.SpinActualNativeEnergyGerms
namespace EMClassification.Tod3.Recovery
open PairedGeometry SpinEnd EMClassification.PairedFlux
open Set Filter Function Tod4 RestHarmonic SpinClifford SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6700000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_two_original_sections_already_pay_all_native_scalar_curvature_and_Dirac_fields_in_the_same_global_Gauss_book_whenever_their_true_lapse_and_mean_curvature_conditions_hold
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σo σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (os:∀q,H.actualOrbitProjection (σo q)=q)
    (hs:∀q,H.actualOrbitProjection (σ q)=q)
    (n:(q:OrbitSpace H.flow H.outside)→TVec (σo q).val) (un:∀q,H.g (σo q).val (n q) (n q)= -1)
    (la:∀q,-(H.g (σo q).val (D.a⁻¹ • H.T (σo q).val) (n q))∈Ioo (0:ℝ) 1)
    (charts:(OrbitSpace H.flow H.outside)→OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel)
    (mem:∀q,q∈(charts q).source) (θ:ℝ):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let κ:=fun q=>(σ q).val
    let κo:=fun q=>(σo q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let R:=knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ θ
    let Ω:MetricField M:=fun z=>(R z).1
    let B:MetricField M:=fun z=>(R z).2
    let b:((z:M)→TVec z→L[ℝ]ℝ):=fun z=>met z (D.a⁻¹ • H.T z)
    ContMDiff CutModel STModel ∞ σo → ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (charts q) (charts q).source) →
    (∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (charts q).symm (charts q).target) →
    (∀q,∀v:TangentSpace CutModel q,v≠0→0<H.g (κo q) (mfderiv CutModel STModel κo q v) (mfderiv CutModel STModel κo q v)) →
    (∀q,∀v:TangentSpace CutModel q,v≠0→0<met (κ q) (mfderiv CutModel STModel κ q v) (mfderiv CutModel STModel κ q v)) →
    ∃ (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (P:RestActualNativeSection C H.outside)
        (E₀ Z:RestActualSpatialDivergenceField C),
      KnActualEveryNativeOrbitChartIsPositiveForTheOriginalPhysicalHodgeAtItsOwnMarkedEvent H D σ C ∧ P.lift=κ ∧ (∀p,C.chart p=charts p ∨ C.chart p=knActualReflectedPhysicalOrbitChart (charts p)) ∧
      (∀p y,C.metric p y=knActualOriginalSectionIntrinsicMetric C κ met p y) ∧
      (∀p y i,E₀.vector p y i=restMassActualNativeSectionPointSign H D.orientation (κ∘(C.chart p).symm) y*
        restActualSpatialCyclicDensity (P.nativeForm B p y) i/actualHorizontalChartDensity (C.metric p) y) ∧
      Z.vector=knActualPhysicalRaisedSectionCurvatureOnShift P Ω b ∧
      (∀p,E₀.divergence p=restActualWrittenVectorDivergence C E₀.vector p (C.chart p p)) ∧
      (∀p,Z.divergence p=restActualWrittenVectorDivergence C Z.vector p (C.chart p p)) ∧
      ∀q,let e:=C.chart q
        let α:=D.a⁻¹
        let H':=knActualInputAtPositiveMarkedStationaryClock H α (inv_pos.mpr D.a0)
        let reg:H'.outside=H.outside:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α (inv_pos.mpr D.a0) H.R
        let pt:H'.outside:=⟨(σ q).val,reg.symm ▸ (σ q).property⟩
        let s:=fun z:E=>(restMassActualProductChartRead (actualRecoveryNativeSectionAdaptedProduct H D σ) e α z).val
        ∃N:ActualAffinePhysicalBox H' pt,
          let Er:=knActualRawPhysicalMarkedErnst H D ∘ s
          let U:=originalU Er
          let F₀:=actualRecoveryUnrotateTensor H.F (actualOrientedDual D.orientation H.g H.F) (Real.cos θ) (-Real.sin θ)
          let Φ:=fun z:E=>Complex.mk (Real.cos θ) (Real.sin θ)*N.originalPhi (fun v=>α*D.electric v) (fun v=>α*D.magnetic v) z
          let F:=actualRecoveryNativeOriginalComplexTensor s F₀ (actualOrientedDual D.orientation H.g F₀)
          let K:=N.originalCorrected (fun v=>α*D.electric v) (fun v=>α*D.magnetic v)
          let t:=Real.pi/2
          let w:=actualRecoveryNativeGaugeFromOldMetric N.metric (registeredAngleD U t)
          let G:=registeredAngleMetric N.metric U (fun _=>w) t
          let C₀:=actualRecoveryPrescribedNativeSpatialCurvature w U K
          let Rv:=registeredAngleSecond U K (fun _=>w) t
          let β:=fun z:E=>(writtenAngleQSecond (U z) t).im
          let ι:=restTimeWrittenSlice 0
          let y₀:=e q
          let he:=C.metric q
          let h:=fun v=>restMassPhysicalSpatialBlock G (ι v)
          let I:=fun v (i j:Ix3)=>(Rv (ι v) i.succ j.succ).im
          let Q:=fun v=>C₀ (ι v)
          let covX:=knActualOriginalSectionCovector C κ b q
          let X:=fun v=>(actualRecoveryTrueProductShift G (ι v)).ofLp
          let Ee:=fun v=>(E₀.vector q v).ofLp
          let Ze:=fun v=>(Z.vector q v).ofLp
          let E₂:=fun v=>horizontalCurvatureDensityRead (actualHorizontalChartDensity h v) (I v)
          let c:=fun v=>horizontalCurvatureDensityRead (actualHorizontalChartDensity h v) (Q v)
          let E₁:=fun v=>E₂ v-(β (ι v)/2) • c v
          let Zr:=fun v=>(h v)⁻¹ *ᵥ (Q v *ᵥ X v)
          let y:=ι y₀
          let la:=restMassTrueGraphLapse G y
          let m:=(1+N.metric y 0 0)/(2*registeredAngleD U t y)
          let Kₛ:=knActualNativeOriginalSliceCoordinateShape G y
          let V:=knActualDiracSecondPotentialOnTheGenuineSection H D σ
          let po:=fun v=> -(V (e.symm v)).re
          let rr:=actualNativeFullScalarCurvature he y₀
          N.q=e q ∧ (∀z,(N.read z).val=s z) ∧ y∈N.dom ∧
          ActualOriginalRotationChart N.dom N.metric Er Φ F K ∧ (∀z∈N.dom,0<1+N.metric z 0 0) ∧
          (∀v,ι v∈N.dom→∀u:Tangent,u≠0→0<spinPhysicalQuadratic (h v) u) ∧
          he=ᶠ[𝓝 y₀]h ∧ Ee=ᶠ[𝓝 y₀]E₁ ∧ Ze=ᶠ[𝓝 y₀]Zr ∧
          (he y₀)⁻¹ *ᵥ covX y₀=X y₀ ∧
          (la≤m → Matrix.trace ((h y₀)⁻¹*Kₛ)=0 →
            ∃d:KnActualPairedDiracSectionPoint (he y₀) (Ee y₀) (Ze y₀) (E₀.divergence q) (Z.divergence q) rr (po y₀) la,
              KnActualTheChosenDiracSlotHasItsGenuineOriginalSourceAt H D σ C θ q d.S d.K d.Ef d.X d.db d.b ∧
              ContDiffAt ℝ ∞ po y₀ ∧ ContDiffAt ℝ ∞ ((restMassTrueGraphLapse G)∘ι) y₀ ∧
              actualNativeFrameD he po y₀=d.S.n • d.Ef-cross3 d.X d.S.magnetic ∧
              actualNativeFrameD he ((restMassTrueGraphLapse G)∘ι) y₀=d.S.p • d.Ef-matrixAt d.K d.X-
                d.b • d.S.magnetic-pRaw d.S.a d.S.j d.S.E₁ d.S.B₁-(d.S.n/2) • cross3 d.X d.S.c):=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  let _:IsManifold CutModel ∞ (OrbitSpace H.flow H.outside):=H.actualOrbitIsManifold
  intro κ κo met R Ω B b so ss cc ci p₀ p₁
  obtain ⟨C,P,E₀,Z,originalOrientation,pl,marks,cm,ec,zc,de,dz,rooms⟩:=
    kn_actual_the_original_two_true_sections_construct_their_two_physical_Maxwell_and_curvature_currents_together_with_their_entire_Ricci_and_divergence_rooms_and_the_actual_Hodge_sign_at_every_chosen_source_mark H D σo σ os hs n un la charts mem θ so ss cc ci p₀ p₁
  refine ⟨C,P,E₀,Z,originalOrientation,pl,marks,cm,ec,zc,de,dz,?_⟩
  intro q e α H' reg pt s
  obtain ⟨N,cq,read,ctr,src,safe,hp,gm,ee,zz,ed,zd,ric,shift⟩:=rooms q
  refine ⟨N,?_⟩
  intro Er U F₀ Φ F K t w G C₀ Rv β ι y₀ he h I Q covX X Ee Ze E₂ c E₁ Zr y la₀ m Kₛ V po rr
  refine ⟨cq,read,ctr,src,safe,hp,gm,ee,zz,shift,?_⟩
  intro price max
  let b':=fun v:SpaceModel=>(knActualOriginalReducedSecondPotential Er (ι v)).im
  let E':=fun v:SpaceModel=>E₂ v-(b' v/2) • c v
  have inO:∀ᶠ v in 𝓝 y₀,ι v∈N.dom:=(rest_time_written_slice_hasFDerivAt 0 y₀).continuousAt (src.ernst.isOpen.mem_nhds ctr)
  have eq:E₁=ᶠ[𝓝 y₀]E':=by
    filter_upwards [inO] with v hv
    have un:U (ι v)≠0:=actual_recovery_positive_original_q_zero_implies_nonvanishing_of_its_Ernst_denominator N.dom N.metric Er Φ F K src (ι v) hv (safe (ι v) hv)
    have ve:writtenAngleQSecond (U (ι v)) t=knActualOriginalReducedSecondPotential Er (ι v):=by
      change 1-(1+cosAngle t)/chiAngle (U (ι v)) t= -(sinAngle t)*(1-U (ι v))/chiAngle (U (ι v)) t
      rw [show cosAngle t=0 by simp [t,cosAngle],show sinAngle t=1 by simp [t,sinAngle],kn_sZero_actual_angle_uses_U]
      field_simp [un]
      ring
    change E₂ v-((writtenAngleQSecond (U (ι v)) t).im/2) • c v=E₂ v-((knActualOriginalReducedSecondPotential Er (ι v)).im/2) • c v
    rw [ve]
  have ed':E₀.divergence q=actualHorizontalIntrinsicDivergence h E' y₀:=
    ed.trans (actual_native_intrinsic_divergence_on_same_germ (h:=h) (Filter.EventuallyEq.rfl) eq)
  have pa:po=(fun z:E=> -(knActualOriginalReducedSecondPotential Er z).re)∘ι:=
    (kn_actual_the_registered_second_potential_used_by_the_Dirac_book_is_the_same_original_scalar_in_every_actual_section_chart_with_its_whole_first_germ H D σ hs e).2.2.1
  rw [pa]
  obtain ⟨d,report,_,_,_,_,_,_,ps,ns,dp,dn⟩:=
    kn_actual_the_true_original_stationary_Ernst_room_produces_the_entire_native_paired_Dirac_point_with_the_actual_incoming_metric_and_both_actual_vector_germs_and_Ricci_and_Killing_shape_derivatives N.dom N.metric Er Φ F K src safe y₀ ctr he Ee Ze (E₀.divergence q) (Z.divergence q) rr hp price max gm (ee.trans eq) zz ed' zd ric
  exact ⟨d,⟨N,cq,read,ctr,src,safe,gm.self_of_nhds,report⟩,ps,ns,dp,dn⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_two_original_sections_already_pay_all_native_scalar_curvature_and_Dirac_fields_in_the_same_global_Gauss_book_whenever_their_true_lapse_and_mean_curvature_conditions_hold
