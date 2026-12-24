import C30RSeatEndsTheActualPositiveGravityOrdinaryEndHasItsOwnCountedRindlerClockBothPhysicalFieldsTheSharpCoframeOrdersAndTheSpacelikeLevelsAtAllOriginalTimesInTheSameMaterialExponentialR2
import C30RTod5ACofinalNativePhysicalClockAndItsOwnLateChartGiveTheExactInnerRimPacketWithNoClockChoiceR2
import C30RTod5TheOriginalLateLogChangeOnlyRestrictsTheVerySameOrbitReaderAndItsExactPhysicalInverseR2
import C30RTod5TheAlreadyCountedNormalizedOrdinaryWriterPaysBothSmoothDirectionsOfItsVerySameLateLogarithmicOrbitChart
import C30RTod5TheSameCountedPositiveGravityEndProducesItsOwnStationaryTemporalClockAndBothPhysicalMarginsOnTheWholeDeepLogCollarR2
import C30RTod5TheOriginalOrdinaryRindlerRecutHasTheSameSmoothPhysicalOrbitProductAndExactlyItsOldCompactTruncationsR2
import C30RTod5TheOrdinaryRindlerZeroTimeChartReadsTheSameActualSpacetimeFibreAtItsExactPositiveCapRadiusR2
import C30RTod5AnActualPositiveGravityClockCanUseItsLiteralRindlerDepthWithoutAnyNewPhysicalClock

namespace EMClassification.Tod4
open Set Function Filter Topology C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₃" => (ModelWithCorners.prod RModel I₂)

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The fixed positive-gravity Gaussian packet supplies all the
clock and smooth chart facts for its actual Rindler cap. Neither the
angular label nor the physical zero-time reference is chosen again. -/
def OriginalPhysicalPositiveGravityRindlerFieldsOfThisSpecificOrdinaryTerminalClockAndItsZeroCut
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
 (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))(up:Bool)(κ T:ℝ)(ch:ChartedSpace Ω ↥c.val)
 (j:ℝ→ℝ×↥c.val→M)(t:M→ℝ)(zero:ℝ→↥c.val→M):Prop :=
 0<κ ∧ 0<T ∧ ActualPositiveOrdinaryMetricFaradayRindlerTimeAndCoframeOfOneRegisteredPhysicalEnd R c e up κ T ch j ∧
 (∃ w>0,∀r∈Ioo (0:ℝ) w,∀s:ℝ,∀y:↥c.val,t (j r (s,y))=orientedStationaryTime up (s-(2*κ)⁻¹*Real.log r)) ∧
 ∀s y,zero s y=j ((κ/2)*(Real.exp (-s))^2) (-((2*s-Real.log (κ/2))/(2*κ)),y)

theorem the_clock_zero_rim_of_this_single_genuine_positive_gaussian_writer_carries_its_own_sharp_metric_and_faraday_model_and_its_exact_physical_time_at_every_real_material_time
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
    {Idx:Type*}(book:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) Idx)(i:Idx)
    (R:OriginalC30RSignedDegreeSection H)
    {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)
    (up:Bool)(T κ:ℝ)(Tp:0<T)(kp:0<κ)
    (D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
    (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N κ)
    (L:SpaceTimeModel≃L[ℝ]C30RTod5GaussianChartModel)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
    (b:ℝ)(bp:0<b)(ba:b<D.a)
    (room:(book.room i:Set (OrbitSpace H.flow H.outside))=e.source)(depth:book.depth i=fun q=>(e q).1)
    (target:e.target=Ioi (-Real.log b)×ˢ(univ:Set ↥c.val))
    (closed:∀s> -Real.log b,IsClosed (e.symm '' (Ici s×ˢ(univ:Set ↥c.val))))
    (read:∀s> -Real.log b,∀y:↥c.val,∃r:↥(Ioo (0:ℝ) D.a),r.val=Real.exp (-s)∧e.symm (s,y)=D.b (r,y)) :
    let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • N w)
    (∀v:↥(Ioo (0:ℝ) D.a)×↥c.val,∃h:J v.1.val (0,v.2)∈H.outside,D.b v=H.actualOrbitProjection ⟨J v.1.val (0,v.2),h⟩)→
    letI:ChartedSpace Ω ↥c.val:=ch
    (∃δ>0,∀r∈Ioo (-δ) δ,∀y:↥c.val,
      let F:=fun z:ℝ×(ℝ×↥c.val)=>J z.1 z.2
      let M₄:=RModel.prod (RModel.prod I₂)
      ∃U:OpenPartialHomeomorph (ℝ×(ℝ×↥c.val)) M,
        (r,0,y)∈U.source ∧ EqOn F U U.source ∧
        ∀z∈U.source,ContMDiffAt M₄ STModel ∞ F z ∧ ContMDiffAt STModel M₄ ∞ U.symm (F z))→
    ∃ packet:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥c.val) book i,
      packet.charted=ch ∧
      let zero:=fun (s:ℝ)(y:↥c.val)=>J ((κ/2)*(Real.exp (-s))^2) (-((2*s-Real.log (κ/2))/(2*κ)),y)
      OriginalPhysicalPositiveGravityRindlerFieldsOfThisSpecificOrdinaryTerminalClockAndItsZeroCut R c e up κ T ch J packet.time.t zero ∧
      ∀s>packet.cut,∀y:↥c.val,
        let r:=(κ/2)*(Real.exp (-s))^2
        let p:=zero s y
        ∃h:p∈H.outside,packet.chart.symm (s,y)=H.actualOrbitProjection ⟨p,h⟩ ∧
          packet.time.t p=0 ∧ Real.sqrt (2*r/κ)=Real.exp (-s) := by
  classical
  let Q:=OrbitSpace H.flow H.outside
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:ChartedSpace Ω ↥c.val:=ch
  letI:IsManifold I₂ ∞ ↥c.val:=model.2.1
  intro J base charts
  obtain ⟨δ,dp,rooms⟩:=charts
  have ps:ContMDiff I₃ I₂ ∞ (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2):=by
    obtain ⟨_,_,_,_,_,_,_,_,p,_⟩:=model
    exact p
  have model₀:=model
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ε,ep,fl⟩:=model₀
  have flight:∀r∈Ioo (0:ℝ) ε,∀w:ℝ×↥c.val,∀s,J r (w.1+s,D.P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (J r w):=by
    intro r rr w s
    exact (fl r ⟨(neg_lt_zero.mpr ep).trans rr.1,rr.2⟩ w).2.1 s
  let low:=max (max (-Real.log b) (-Real.log ε)) (-Real.log δ)
  let cut:=low+1
  have oldLow:-Real.log b<cut:=((le_max_left _ _).trans (le_max_left _ _)).trans_lt (lt_add_one low)
  have sm:=c30rTod5_the_same_log_orbit_chart_is_smooth_deep_inside_every_already_normalized_counted_ordinary_writer
    R D (fun z=>J z.1 z.2) ps base up ε ep flight e b bp ba target read δ dp
    (fun r rr y=>rooms r ⟨(neg_lt_zero.mpr dp).trans rr.1,rr.2⟩ y)
  obtain ⟨e',et,es,write,inverse,ef,eb⟩:=
    c30rTod5_the_same_original_log_reader_can_be_restricted_to_its_literal_late_product_in_both_smooth_directions
      CutModel e (-Real.log b) cut oldLow target (fun s hs y=>sm s ((lt_add_one low).trans hs) y)
  let b':=Real.exp (-cut)
  have bp':0<b':=Real.exp_pos _
  have ba':b'<D.a:=((Real.exp_lt_exp.mpr (by linarith only [oldLow] : -cut<Real.log b)).trans_eq (Real.exp_log bp)).trans ba
  have lcd:-Real.log b'=cut:=by dsimp only [b'];rw [Real.log_exp,neg_neg]
  have et':e'.target=Ioi (-Real.log b')×ˢ(univ:Set ↥c.val):=lcd.symm ▸ et
  have cl(s:ℝ)(hs:cut<s):IsClosed (e'.symm '' (Ici s×ˢ(univ:Set ↥c.val))):=by
    rw [inverse]
    exact closed s (oldLow.trans hs)
  have rr(s:ℝ)(hs:cut<s)(y:↥c.val):∃r:↥(Ioo (0:ℝ) D.a),r.val=Real.exp (-s) ∧ e'.symm (s,y)=D.b (r,y):=by
    rw [inverse]
    exact read s (oldLow.trans hs) y
  let k₀:=Real.log (κ/2)
  let changeOfDepth:=c30rTod5ActualRindlerClockZeroRebase κ D.P.eval ps.continuous D.P.zero D.P.add
  let k:=e'.trans changeOfDepth.toOpenPartialHomeomorph
  let l:=(cut+k₀)/2
  obtain ⟨ks,kt,kf,kb,kr,late⟩:=
    c30rTod5_the_actual_ordinary_positive_surface_gravity_clock_zero_rebase_keeps_the_same_orbit_chart_and_its_exact_closed_and_open_rindler_cuts
      I₂ CutModel e' cut κ D.P.eval ps D.P.zero D.P.add et cl ef eb
  obtain ⟨w,wp,old,price⟩:=
    c30rTod5_the_actual_counted_positive_gravity_end_pays_its_whole_native_log_clock_its_future_cone_and_its_original_log_depth
      R c up T κ Tp kp D ch u V N model adm L e' b' bp' ba' et' (fun s h=>rr s (lcd ▸ h)) base
  have kd(q:Q):(k q).1=((e' q).1+k₀)/2:=rfl
  obtain ⟨a,_,now,equal⟩:=
    c30rTod5_the_original_stationary_clock_on_a_true_positive_gravity_collar_keeps_its_actual_aperture_in_the_new_rindler_depth adm e' k ks k₀ kd w wp l old
  obtain ⟨B,Bl,exactEvent⟩:=
    c30rTod5_the_original_ordinary_positive_gravity_cut_is_written_at_literal_zero_clock_and_its_true_rindler_radius_on_the_same_orbit
      R c D J base up ε ep flight e' k cut κ kp rr kr old.t w wp (fun r h s y=>(price r h s y).1)
  let finalCut:=max a B
  have inc:{q:Q|q∈k.source∧finalCut<(k q).1}⊆{q:Q|q∈k.source∧a<(k q).1}:=
    fun _ h=>⟨h.1,(le_max_left _ _).trans_lt h.2⟩
  let last:=c30rTod5_restrictTheSamePhysicalRimClock adm now inc
  have sub:k.source⊆e.source:=fun q h=>(es ▸ (ks ▸ h)).1
  have cofinal(s:ℝ)(h:l<s):∃a:ℝ,e.symm '' (Ioi a×ˢ(univ:Set ↥c.val))⊆k.symm '' (Ioi s×ˢ(univ:Set ↥c.val)):=by
    refine ⟨2*s-k₀,?_⟩
    rw [(late s h).2.1,inverse]
  obtain ⟨packet,pch,pe,_,bigger,ts⟩:=
    c30rTod5_an_actual_inner_clock_and_its_cofinal_physical_smooth_product_make_one_late_packet_on_the_same_label
      adm book i e k room depth sub l finalCut kt last ⟨kf,kb⟩ (fun s hs=>(late s hs).2.2.1) cofinal
  have fields:=the_one_counted_ordinary_end_at_positive_gravity_has_its_own_true_clock_and_time_leg_its_sharp_metric_and_faraday_quadrant_and_its_uniform_mean_curvature_in_all_time_translates
    R c D up T Tp ch u V N κ kp model e b bp ba target read base
  have time:packet.time.t=old.t:=ts.trans equal
  refine ⟨packet,pch,?_⟩
  dsimp only
  refine ⟨⟨kp,Tp,fields,⟨w,wp,?_⟩,fun _ _=>rfl⟩,?_⟩
  · intro r rr s y
    rw [time]
    exact (price r rr s y).1
  intro s ds y
  let r:=(κ/2)*(Real.exp (-s))^2
  let p:=J r (-((2*s-Real.log (κ/2))/(2*κ)),y)
  obtain ⟨h,ev,zero,rp⟩:=exactEvent s ((le_max_right _ _).trans_lt (bigger.trans_lt ds)) y
  have Z:packet.time.t=old.t:=ts.trans equal
  exact ⟨h,pe.symm ▸ ev,by rw [Z];exact zero,rp⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.the_clock_zero_rim_of_this_single_genuine_positive_gaussian_writer_carries_its_own_sharp_metric_and_faraday_model_and_its_exact_physical_time_at_every_real_material_time
