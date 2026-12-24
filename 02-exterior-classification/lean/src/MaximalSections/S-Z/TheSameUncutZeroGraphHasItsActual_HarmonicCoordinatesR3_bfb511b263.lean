import C30RTod5TheAlreadyChosenUnitHarmonicEndReadsItsTrueZeroSharpMatrixAndTheSameNativeClockTransitionR3
import C30RTod5TheSameZeroSharpGraphConormalPaysItsExactOpticalPressureAndTrueDensitizedRowsR2
import C30RTod5TheUnscaledOriginalHarmonicErnstAndADMWordsSupplyItsOwnOpticalContactTailR5
import C30RSeatHorizontalStationaryFlux
import C30RSeatHorizontalRegularRoom
import C30RTod5TheActualStationaryReflectionTransportsTheTrueGraphPressureAndDivergenceR5

namespace EMClassification.Tod4
open Set Filter Function Matrix C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux Tod3.RestNewton
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5700000

variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)} {τ:ℝ}
local notation "Q" => C30RBase H

/-- The native zero equation of the actual uncut physical graph is
the divergence of its own stationary density in the original Cartesian
harmonic mark. Both fluxes still use the same original event and clock. -/
theorem c30rTod5_the_same_physical_uncut_zero_graph_satisfies_the_exact_stationary_density_equation_in_its_original_unit_harmonic_chart
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(mp:0<N.sameADMMass)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (k:OpenPartialHomeomorph Q SpaceModel)(e:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(b:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k e b)
    (u:Q→ℝ)(gap:∀y∈H.outside,c30rOriginalF H y<1):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let C:=N.A.toPhysicalChart
    let Z:=restTimeWrittenSlice τ
    let ψ:=restMassActualOriginalHarmonicTwist H N.twist N.a N.a0 N.m N.A.inverseChart
    let U:=actualWeakErnstU (fun x=>C.ernst ψ (Z x))
    let f:=fun x=> -C.metric (Z x) 0 0
    let d:=fun x=>Complex.normSq (U x)
    let Λ:=fun x=>Real.sqrt (f x/d x)
    let σ:=fun x=>f x/((1-f x)*Λ x)
    let γ:=fun x=>restActualPhysicalOrbitMetric C.metric (Z x)
    let θ:=fun x=>restActualPhysicalOrbitShift C.metric (Z x)
    let v:=u∘k.symm
    let A:=fun x i=>actualOuterNativePressureRow (γ x) (Λ x) (σ x) (θ x)
      (fun j=>normCutSpatialPartial v x j) i
    ContMDiff CutModel RModel ∞ u→
    (∀q:Q,c30rZeroPhysicalGraphLaw N Qe q (c30rNativeHeight H u q))→
    ∃ R≥1,(∀x:SpaceModel,R<‖x‖→ContDiffAt ℝ ∞ v x) ∧
      ∀x:SpaceModel,R<‖x‖→
      0<1-actualOuterNativePressureNormSquare (γ x) (Λ x) (σ x) (θ x)
        (fun j=>normCutSpatialPartial v x j) ∧ actualSpatialCoordinateDivergence A x=0:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro C Z ψ U f d Λ σ γ θ v A uS law
  obtain ⟨Ro,_,metric⟩:=
    c30rTod5_the_same_unit_harmonic_mark_reads_the_actual_zero_sharp_matrix_in_its_unscaled_optical_data
      N Qe unit qa qb qψ k e b AF
  obtain ⟨rk,_,_,_,kt,_,kS,kI,_⟩:=AF
  obtain ⟨Rm,Rm1,_,_,κ,κp,Pc,Pc0,Bc,Bc0,K,K0,T,T0,back⟩:=
    c30rTod5_the_original_unscaled_harmonic_ernst_tail_already_supplies_its_every_optical_contact_background_slot H τ N mp
  let R:=max (max Ro Rm) rk
  have ro:Ro≤R:=(le_max_left _ _).trans (le_max_left _ _)
  have rm:Rm≤R:=(le_max_right _ _).trans (le_max_left _ _)
  have R1:1≤R:=Rm1.trans rm
  have tail(x:SpaceModel)(hx:R<‖x‖):x∈k.target:=by
    rw [kt]
    exact (le_max_right _ _).trans_lt hx
  have vS:ContDiffOn ℝ ∞ v k.target:=contMDiffOn_iff_contDiffOn.mp (uS.comp_contMDiffOn kI)
  let L:=fun x=>d x/(1-f x)
  let X:=fun w:SpaceTimeModel=>(restMassActualProductChartRead N.product k 1 w).val
  let B:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe 0)
  refine ⟨R,R1,fun x hx=>vS.contDiffAt (k.open_target.mem_nhds (tail x hx)),?_⟩
  intro x hx
  let p:=k.symm x
  let a:=extChartAt CutModel p
  let F:=a∘k.symm
  let h:=c30rNativeHeight H u p
  let c:=c30rModelCenter H p
  let r:=c30rHeightPoint h
  let j:=c30rHeightPoint v
  let G:=c30rGSharpFromOriginal N Qe p 0
  let W:=fun y=>stationaryGraphPressure G (c30rHeightSlope h) (r y)
  let D:=fun y i=>c30rPulledSpatialFlux G h i y
  let D':=fun y i=>stationaryGraphSpatialFlux B (actualGraphVerticalPhysicalSlope v) (j y) i
  have af:p∈a.source:=mem_extChartAt_source p
  have ac:c∈a.target:=a.map_source af
  have fc:F x=c:=rfl
  have hs (y:SpaceModel)(hy:y∈a.target):ContDiffAt ℝ ∞ h y:=by
    have inv:ContMDiffAt CutModel CutModel ∞ a.symm y:=
      (contMDiffOn_extChartAt_symm (I:=CutModel) (n:=∞) p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hy)
    exact contMDiffAt_iff_contDiffAt.mp (uS.contMDiffAt.comp y inv)
  have zc(y:SpaceModel)(hy:y∈a.target):c30rInsideSource H p (r y):=by
    change (actualAxisRepack (c30rHeightPoint h y)).2∈a.target
    rw [c30rHeightPoint_spatial]
    exact hy
  have gb(y:SpaceModel):c30rOriginalF H (c30rLocalGraphInSpacetime N p h y)<1:=
    gap _ (N.product ((actualAxisRepack (r y)).1,a.symm (actualAxisRepack (r y)).2)).property
  have hp:0<W c:=(law p).2.2.2.1
  have jD:ContDiffAt ℝ ∞ r c:=actualAxisRepack.symm.contDiff.contDiffAt.comp c ((hs c ac).prodMk contDiffAt_id)
  have gSmooth:ContDiffAt ℝ ∞ G (r c):=
    (c30rGenuineSharpMetricAndPricesSmooth N Qe p 0 ⟨le_rfl,zero_le_one⟩ (r c) (zc c ac) (gb c)).1
  have gj:MetricJetAt G (r c):=fun i l=>differentiableAt_pi.mp
    (differentiableAt_pi.mp (gSmooth.differentiableAt (by simp)) i) l
  have dd:DifferentiableAt ℝ (fderiv ℝ h) c:=((hs c ac).fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero
  have slopeD:DifferentiableAt ℝ (c30rHeightSlope h) (r c):=
    (c30rPhysicalHeightHessianJet h (r c) ((c30rHeightPoint_spatial h c).symm ▸ dd)).1
  have pc:ContinuousAt W c:=
    (c30rTrueSharpGraphPressureContinuousAt G (c30rHeightSlope h) (r c) gj slopeD hp).comp jD.continuousAt
  have raw(y:SpaceModel)(hy:R<‖y‖)(ha:k.symm y∈a.source):
      ContDiffAt ℝ ∞ F y ∧ IsUnit (actualSpatialJacobian F y).det ∧
      ∀t:ℝ,B (restTimeWrittenSlice t y)=
        (actualFillingStationaryBlock (actualSpatialJacobian F y)).transpose*
        G (actualAxisRepack.symm (0,F y))*actualFillingStationaryBlock (actualSpatialJacobian F y):=by
    have yn:y≠0:=norm_ne_zero_iff.mp (zero_lt_one.trans (R1.trans_lt hy)).ne'
    obtain ⟨fs,rank,value⟩:=
      c30rTod5_the_actual_unit_harmonic_writer_and_each_real_native_room_have_the_same_sharp_tensor_at_every_time
        N Qe unit k p y (tail y hy) yn kS kI ha
    exact ⟨fs,rank,fun t=>value 0 t⟩
  have Fd:ContDiffAt ℝ ∞ F x:=(raw x hx af).1
  have pnc:∀ᶠ y in 𝓝 x,0<W (F y):=by
    have S₁:ContinuousAt W (F x):=fc.symm ▸ pc
    have wp:0<W (F x):=by rw [fc];exact hp
    exact (S₁.comp Fd.continuousAt).eventually (Ioi_mem_nhds (show 0<(W∘F) x from wp))
  have an:∀ᶠ y in 𝓝 x,k.symm y∈a.source:=
    (k.symm.continuousAt (tail x hx)) ((isOpen_extChartAt_source p).mem_nhds af)
  have rn:∀ᶠ y:SpaceModel in 𝓝 x,R<‖y‖:=(isOpen_lt continuous_const continuous_norm).eventually_mem hx
  obtain ⟨O,sub,Oo,Xo⟩:=_root_.eventually_nhds_iff.mp (rn.and (an.and pnc))
  have fixed(y:SpaceModel)(hy:y∈O):G (r (F y))=G (actualAxisRepack.symm (0,F y)):=by
    let w₀:=actualAxisRepack.symm (0,F y)
    have zz:c30rInsideSource H p w₀:=by
      change (actualAxisRepack (actualAxisRepack.symm (0,F y))).2∈a.target
      rw [ContinuousLinearEquiv.apply_symm_apply]
      change a (k.symm y)∈a.target
      exact a.map_source (sub y hy).2.1
    have same:r (F y)=w₀+h (F y) • eAxis 0:=c30rHeight_shift_of_zero h (F y)
    exact (congrArg G same).trans (c30rTrueSourceScalarFlow N Qe p w₀ zz (h (F y)) 0).2
  have Rj(y:SpaceModel)(hy:y∈O):IsUnit (G (r (F y))).det:=
    c30rPressure_forces_metric_nonsingular G (c30rHeightSlope h) (r (F y)) (sub y hy).2.2
  have jt(y:SpaceModel):j y=restTimeWrittenSlice (v y) y:=by
    apply actualAxisRepack.injective
    exact (actualAxisRepack.apply_symm_apply _).trans
      (Prod.ext (rest_time_written_slice_reads _ _ 0).1 (rest_actual_graph_projection_slice _ _)).symm
  have cross(y:SpaceModel)(hy:y∈O):
      B (j y)=(actualFillingStationaryBlock (actualSpatialJacobian F y)).transpose*
      G (r (F y))*actualFillingStationaryBlock (actualSpatialJacobian F y):=by
    rw [jt y,fixed y hy]
    exact (raw y (sub y hy).1 (sub y hy).2.1).2.2 (v y)
  have gy(y:SpaceModel)(hy:y∈O):(B (j y)).transpose=B (j y):=by
    rw [cross y hy,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,c30rPhysicalSharp_symmetric N Qe p 0,mul_assoc]
  have slope(v₀:SpaceModel→ℝ):actualGraphVerticalPhysicalSlope v₀=c30rHeightSlope v₀:=by
    funext z i
    exact actualGraph_same_regraph_actual_slope_in_Appendix_axis v₀ ((actualAxisRepack z).2) i
  obtain ⟨ud,src⟩:=c30rTrueFourDivergenceIsOwnGraphFlux N Qe p 0 ⟨le_rfl,zero_le_one⟩ h c
    ((hs c ac).differentiableAt (by simp)) dd (zc c ac) (gb c) hp
  have dz:actualSpatialCoordinateDivergence D c=0:=by
    have d0:= (law p).1
    change chartVectorDivergence G (stationaryGraphNormalCoord G (c30rHeightSlope h)) (r c)=0 at d0
    have nz:(G (r c)).det≠0:=by
      have nz₀:=isUnit_iff_ne_zero.mp (Rj x Xo)
      rw [fc] at nz₀
      exact nz₀
    have den:chartVolumeDensity G (r c)≠0:=by
      unfold chartVolumeDensity
      exact Real.sqrt_ne_zero'.mpr (abs_pos.mpr nz)
    exact (div_eq_zero_iff.mp (src.symm.trans d0)).resolve_right den
  have price(y:SpaceModel)(hy:y∈O):
      stationaryGraphPressure B (actualGraphVerticalPhysicalSlope v) (j y)= W (F y) ∧
      actualSpatialCoordinateDivergence D' y=|(fderiv ℝ F y).det| * actualSpatialCoordinateDivergence D (F y) :=by
    -- All pressure and all tangents are in this one local receiving room.
    have pD(i:Ix3):DifferentiableAt ℝ (fun z=>D z i) (F y):=by
      have yy:F y∈a.target:=a.map_source (sub y hy).2.1
      have diff:DifferentiableAt ℝ (fderiv ℝ h) (F y):=
        ((hs _ yy).fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero
      exact (c30rTrueFourDivergenceIsOwnGraphFlux N Qe p 0 ⟨le_rfl,zero_le_one⟩ h (F y)
        ((hs _ yy).differentiableAt (by simp)) diff (zc _ yy) (gb _) (sub y hy).2.2).1 i
    have Hsym(z:SpaceModel)(hz:z∈O):((G (r (F z)))⁻¹).transpose=(G (r (F z)))⁻¹:=by
      rw [Matrix.transpose_nonsing_inv,c30rPhysicalSharp_symmetric N Qe p 0]
    have Hin(z:SpaceModel)(hz:z∈O):((B (j z))⁻¹).transpose=(B (j z))⁻¹:=by
      rw [Matrix.transpose_nonsing_inv,gy z hz]
    have compat:EqOn v (h∘F) O:=by
      intro z hz
      change u (k.symm z)=u (a.symm (a (k.symm z)))
      rw [a.left_inv (sub z hz).2.1]
    have re:∀z∈O,(actualAxisRepack (r (F z))).2=F z ∧ (actualAxisRepack (j z)).2=z:=
      fun z _=>⟨c30rHeightPoint_spatial h (F z),c30rHeightPoint_spatial v z⟩
    have first (z:SpaceModel)(hz:z∈O):0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope h) (r (F z)):=by
      rw [slope]
      exact (sub z hz).2.2
    simpa only [W,D,D',c30rPulledSpatialFlux,slope h] using
      c30rTod5_the_original_height_pullback_preserves_the_true_pressure_and_transports_its_full_stationary_graph_divergence
        G B r j (fun _=>1) v h F O y Oo hy
        (fun z hz=>((raw z (sub z hz).1 (sub z hz).2.1).1.of_le (by simp)).contDiffWithinAt)
        (fun z hz=>(hs _ (a.map_source (sub z hz).2.1)).differentiableAt (by simp))
        compat re cross
        (fun z hz=>isUnit_iff_ne_zero.mp (raw z (sub z hz).1 (sub z hz).2.1).2.1)
        Rj Hsym Hin (fun _ _=>by simp) (by simpa only [Matrix.det_one] using
          (show ContinuousAt (fun _ : SpaceModel=>(1:ℝ)) (F y) from continuousAt_const)) first
        (fun i=>by simpa only [D,c30rPulledSpatialFlux,slope h] using pD i)
  have dst:actualSpatialCoordinateDivergence D' x=0:=by
    rw [(price x Xo).2,fc,dz,mul_zero]
  have written(y:SpaceModel)(hy:y∈O):
      (0<1-actualOuterNativePressureNormSquare (γ y) (Λ y) (σ y) (θ y)
        (fun j=>normCutSpatialPartial v y j)) ∧ D' y=A y:=by
    have yr:Rm<‖y‖:=rm.trans_lt (sub y hy).1
    have rawy:=back y yr
    have tf:0<f y:=rawy.1.2.1
    have tq:f y<1:=sub_pos.mp rawy.1.2.2.1
    have td:0<d y:=Complex.normSq_pos.mpr rawy.1.2.2.2
    have sy:=(C.symmetric (Z y))
    have gn:=(C.negativeDet (Z y) rawy.1.1)
    have dg:=rest_actual_same_orbit_metric_determinant_positive C.metric (Z y) tf gn sy
    have old:=rest_actual_orbit_block_is_the_same_physical_metric C.metric (Z y) (neg_ne_zero.mp tf.ne') sy
    change C.metric (Z y)=normRestStationaryCovariant (f y) (γ y) (θ y) at old
    have br:B (j y)=horizontalSharpMetric (normRestStationaryCovariant (f y) (γ y) (θ y))
        (frameUnit 0) 1 ((L y)^(-(2/3):ℝ)*d y):=by
      rw [jt y]
      have wt:=(raw y (sub y hy).1 (sub y hy).2.1).2.2
      exact ((wt (v y)).trans (wt 0).symm).trans ((metric y (ro.trans_lt (sub y hy).1)).2.2.trans
        (congrArg (fun U:R4=>horizontalSharpMetric U (frameUnit 0) 1 ((L y)^(-(2/3):ℝ)*d y)) old))
    let w:=fun i=>normCutSpatialPartial v y i
    have sl:actualGraphVerticalPhysicalSlope v (j y)=w:=by
      rw [slope v]
      funext i
      change fderiv ℝ v (actualAxisRepack (c30rHeightPoint v y)).2 (endUnitAxis i)=_
      rw [c30rHeightPoint_spatial]
      rfl
    have hp':0<stationaryGraphPressure B (actualGraphVerticalPhysicalSlope v) (j y):=
      (price y hy).1.symm ▸ (sub y hy).2.2
    let g:=normRestStationaryCovariant (f y) (γ y) (θ y)
    let B₀:=horizontalSharpMetric g (frameUnit 0) 1 ((L y)^(-(2/3):ℝ)*d y)
    have p0:0<stationaryGraphPressure (fun _=>B₀) (fun _=>w) 0:=by
      unfold stationaryGraphPressure at hp' ⊢
      rw [br,sl] at hp'
      exact hp'
    have gd:g.det<0:=(congrArg Matrix.det old) ▸ gn
    have expr:=(c30rTod5_the_actual_zero_sharp_graph_conormal_reads_its_own_unscaled_optical_pressure_and_density_rows
      (f y) (d y) (γ y) (θ y) w tf tq td dg
      ((congrArg Matrix.transpose old.symm).trans (sy.trans old)) gd p0).2.2.2
    have sg:σ y=Λ y*L y:=rawy.2.2.1.2.1
    refine ⟨by rw [sg];exact expr.1,?_⟩
    funext i
    change stationaryGraphSpatialFlux B (actualGraphVerticalPhysicalSlope v) (j y) i=
      actualOuterNativePressureRow (γ y) (Λ y) (σ y) (θ y) w i
    rw [sg]
    unfold stationaryGraphSpatialFlux chartVolumeDensity stationaryGraphNormalCoord stationaryGraphPressure
    rw [br,sl]
    exact expr.2 i
  refine ⟨(written x Xo).1,?_⟩
  have eq:actualSpatialCoordinateDivergence A x=actualSpatialCoordinateDivergence D' x:=by
    unfold actualSpatialCoordinateDivergence
    apply Finset.sum_congr rfl
    intro i _
    have rel:(fun y=>A y i)=ᶠ[𝓝 x](fun y=>D' y i):=
      (Oo.eventually_mem Xo).mono (fun y hy=>congrFun (written y hy).2.symm i)
    exact congrArg (fun T:SpaceModel→L[ℝ]ℝ=>T (endUnitAxis i)) rel.fderiv_eq
  exact eq.trans dst

#print axioms c30rTod5_the_same_physical_uncut_zero_graph_satisfies_the_exact_stationary_density_equation_in_its_original_unit_harmonic_chart
end
end EMClassification.Tod4

