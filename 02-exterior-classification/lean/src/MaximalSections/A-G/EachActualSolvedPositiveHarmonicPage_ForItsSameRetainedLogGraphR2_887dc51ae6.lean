import C30RTod5TheSameActualSolvedPositiveRetainedHarmonicGraphHasItsOwnSmoothUnitNormalAndZeroTraceOnTheRealLogarithmicBox
import C30RTod5EveryActualMaximalRoofInTheSameCanonicalHarmonicLogBoxPaysBothUniformCenterJetPrices
import C30RTod5TheSameCanonicalHarmonicTensorSuppliesItsEntireTrueWeightedLogarithmicAngleRoomAcrossAnyPositiveBandR3

namespace EMClassification.Tod4
open Set Function Filter Topology TopologicalSpace Metric ContinuousLinearMap C30RSeatEnds
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

set_option maxHeartbeats 0 in
/-- The already solved native compact sections on a fixed positive band
pay a single full center-jet price in each unchanged true harmonic
annulus. The same original geometric equation and original time-scale
are used; the hypothesis is only the kept physical height bound there. -/
theorem c30rTod5_every_true_solved_positive_harmonic_graph_has_one_uniform_center_first_jet_and_strict_pressure_on_its_unmodified_far_buffer
    {M S:Type*}[TopologicalSpace M][TopologicalSpace S]
    [ChartedSpace E M][ChartedSpace V S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (k:OpenPartialHomeomorph (C30RBase H) V)
    (eAF:OpenPartialHomeomorph (C30RBase H) (ℝ×ActualEndUnitSphere))(B:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF B)
    (δ:ℝ)(dp:0<δ)(d1:δ≤1)(B₀:ℝ)(B₀p:0≤B₀):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    ∃R≥1,∃p>0,∃D≥0,
    ∀{T:Type*}[TopologicalSpace T][T2Space T][ChartedSpace V T][IsManifold CutModel ∞ T]
      (A:ActualSpatialMetricAtlas T)(F:C30RTod5ActualSameFillingSharpFamily A)
      (P:OpenPartialHomeomorph (C30RBase H) T)(s:ℝ),s∈Icc δ (1:ℝ)→
    ∀ (u:T→ᵇℝ)(q:V),R<‖q‖→
    let e:=‖q‖/128
    let ν:=(2*s)/(1+s)
    let ℓ:=c30rAFSharpLengthUnit s
    let F₀:=c30rTod5TrueAffineHarmonicLogRoom q e ν
    let X:=fun y:V=>(actualAxisRepack (F₀ (actualAxisRepack.symm (0,y)))).2
    let v:=fun y:V=>u (P (k.symm y))
    let h:=fun y:V=>v (X y)/(e*ν)
    let B:=fun z:E=>(restMassActualProductChartRead N.product k 1 z).val
    let K:=fun y:V=>restMassActualNativeSpacetimeTensorPull B (c30rGlobalSharpTensor Qe s) (restTimeWrittenSlice 0 y)
    let a₁:=fun i=>ℓ*c30rTod5CartesianClockMultiplier ν i
    let G:=c30rTod5HarmonicLogWrittenMetric (fun (y:V) (i j:Ix4)=>a₁ i*a₁ j*K (q+e • y) i j)
    let x:=endUnitAxis (0:Ix3)
    (∀y∈ball q (‖q‖/2),y∈k.target ∧ k.symm y∈P.source ∧ |v y|≤B₀)→
    (∀p∈P.source,∀r∈P.source,r∈(extChartAt CutModel p).source→
       let a:=A.chart (P p)
       let e₀:=extChartAt CutModel p
       P r∈a.source ∧ a (P r)=e₀ r ∧ ∀t:ℝ,
       (F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,e₀ r))=
         c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,e₀ r)))→
    (∀p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target)→
    (F.nativeSharp s).pressureAdmissible 0 u→actualFillingCompactADMPhysicalResidual A (F.nativeSharp s) 0 u=0→
    (∀p y,y∈(A.chart p).target→∃L:E≃L[ℝ]E,∀v w,
       chartB ((F.nativeSharp s).metricAt 0 p) (actualAxisRepack.symm (0,y)) v w=graphMinkowskiPair (L v) (L w))→
    ContDiffOn ℝ ∞ h c30rTod5HarmonicComparisonOpenSpatialBox ∧
    p≤stationaryGraphPressure G (actualGraphVerticalPhysicalSlope h) (actualGraphTiltedRepackImmersion h x) ∧
    ∀i:Ix3,|fderiv ℝ h x (endUnitAxis i)|≤D:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  obtain ⟨S,S1,a,b,C,L,a0,b0,C0,L0,ambient⟩:=
    c30rTod5_the_actual_positive_band_sharp_harmonic_end_owns_one_complete_true_logarithmic_comparison_room_at_every_far_center
      N Qe unit qa qb qψ k eAF B AF δ dp d1
  obtain ⟨p,pp,D,D0,center⟩:=
    c30rTod5_one_true_harmonic_log_wall_turns_the_same_geometric_maximality_into_uniform_center_pressure_and_slope_prices a b C L a0 b0 C0 L0
  let r:=max S (128*B₀/δ)
  refine ⟨r,S1.trans (le_max_left _ _),p,pp,D,D0,?_⟩
  intro T _ _ _ _ A F P s ss u q far e ν ℓ F₀ X v h X₀ K a₁ G x kept reg uc pz zero ol
  have sp:0<s:=dp.trans_le ss.1
  have νp:0<ν:=div_pos (mul_pos (by norm_num) sp) (by linarith)
  have νδ:δ≤ν:=ss.1.trans (by
    change s≤2*s/(1+s)
    apply (le_div_iff₀ (show 0<1+s by linarith)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left ss.2 sp.le])
  have ℓp:0<ℓ:=zero_lt_one.trans_le (c30r_real_sharp_length_unit_is_actual_normalizer s sp ss.2).1
  have qn:0<‖q‖:=zero_lt_one.trans (S1.trans_lt ((le_max_left _ _).trans_lt far))
  have ep:0<e:=div_pos qn (by norm_num)
  have size:B₀≤e*ν:=by
    have r0:128*B₀/δ<‖q‖:=(le_max_right _ _).trans_lt far
    have a0':128*B₀<‖q‖*δ:=(div_lt_iff₀ dp).mp r0
    have b0':B₀≤e*δ:=by dsimp only [e];nlinarith
    exact b0'.trans (mul_le_mul_of_nonneg_left νδ ep.le)
  let U:=c30rTod5HarmonicComparisonOpenSpatialBox
  let W:=c30rTod5HarmonicComparisonOpenSpacetimeBox
  obtain ⟨_,rad,buffer,Wo,Uo,WK,_,_⟩:=
    c30rTod5_the_true_old_harmonic_log_box_sits_inside_the_actual_cartesian_buffer_and_receives_its_same_small_height_graph
      (fun _:V=>0) (fun _ _=>by norm_num)
  have points(y:V)(hy:y∈U):0<y 0 ∧ X y∈ball q (‖q‖/2):=by
    let z:=actualAxisRepack.symm ((0:ℝ),y)
    have zw:z∈W:=by change (0:ℝ)∈Ioo (-2:ℝ) 2 ∧ y∈U;exact ⟨by constructor <;> norm_num,hy⟩
    have yp:0<axisRead 1 z:=rad z (WK zw)
    have mem:=buffer (WK zw)
    have bound:‖c30rTod5HarmonicLogSpatialReceiver z‖<64:=by simpa only [mem_ball,dist_zero_right] using mem
    have eq:X y=q+e • c30rTod5HarmonicLogSpatialReceiver z:=
      congrArg Prod.snd
        (c30rTod5_the_actual_affine_harmonic_log_room_keeps_its_own_time_space_and_every_written_differential_column q e ν z yp).1
    refine ⟨yp,?_⟩
    rw [eq,mem_ball,dist_eq_norm,add_comm q,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos ep]
    exact (mul_lt_mul_of_pos_left bound ep).trans_eq (by dsimp only [e];ring)
  have hb (y:V)(hy:y∈U):|h y|≤1:=by
    change |v (X y)/(e*ν)|≤1
    rw [abs_div,abs_of_pos (mul_pos ep νp)]
    apply (div_le_iff₀ (mul_pos ep νp)).mpr
    rw [one_mul]
    exact (kept _ (points y hy).2).2.2.trans size
  obtain ⟨_,_,_,_,_,_,_,jW⟩:=
    c30rTod5_the_true_old_harmonic_log_box_sits_inside_the_actual_cartesian_buffer_and_receives_its_same_small_height_graph h hb
  have gm:=ambient q ((le_max_left _ _).trans_lt far) s ss
  have gc:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) W:=gm.1
  have reality:∀z∈W,(G z).transpose=G z ∧ ∃L:E≃L[ℝ]E,∀v w,chartB G z v w=graphMinkowskiPair (L v) (L w):=gm.2.1
  let U₄:Opens E:=⟨W,Wo⟩
  have tim(z:E)(hz:z∈W):chartB G z (eAxis 0) (eAxis 0)<0:=by
    have H₀:chartB G z (eAxis 0) (eAxis 0)=G z 0 0:=by simp [chartB_eval,eAxis]
    rw [H₀]
    have k₀:(1/2:ℝ)≤ -G z 0 0:=(gm.2.2 z (WK hz)).2.1
    linarith only [k₀]
  obtain ⟨_,_,_,_,_,_,ks,ki,_⟩:=AF
  obtain ⟨hs,ns,g⟩:=c30rTod5_the_same_actual_compact_native_sharp_zero_supplies_the_entire_geometric_law_of_its_real_retained_harmonic_log_roof
    N Qe A F P k u s q e ν ℓ ep νp ℓp U Uo U₄ uc pz zero
    (fun y hy=>let Z:=points y hy;⟨Z.1,(kept _ Z.2).1,(kept _ Z.2).2.1⟩)
    reg ks ki ol jW gc (fun z Z=>(gm.2.2 z (WK Z)).1.ne) (fun z Z=>(reality z Z).1)
    (fun z Z=>(reality z Z).2) tim
  let n:=stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope h)∘actualGraphTiltedRepackImmersion h
  have J:=center G h n hs ns hb gc reality gm.2.2 (fun y Y=>let w:=g y Y;⟨w.2.1,w.2.2.2.1,w.2.2.2.2,w.2.2.1⟩)
  exact ⟨hs,J⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_true_solved_positive_harmonic_graph_has_one_uniform_center_first_jet_and_strict_pressure_on_its_unmodified_far_buffer
