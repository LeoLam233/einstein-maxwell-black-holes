import C30RSeatEndsTheOutgoingPhysicalReturnMultiplierOfEveryActualFixedOpenMaterialRegionIsLocallyConstantInItsOwnSeparatedTopologyR5
import C30RSeatEndsTheWhollyAttainedPhysicalComponentProducesOneIdenticalMarkedReferenceAndItsEntireInjectiveOldSectionSourceBeforeAnyAngularPeriodOrSingleSheetAssumptionR4
import C30RSeatEndsTheActualFiniteTimeAverageOnOneOriginalPartlyMissingPhysicalTubeIsSmoothInTheVerySameOpenArmAndOriginalMarkedMiddleWithoutAnAuxiliaryGaugeR2
import C30RSeatEndsTheMeasuredStationaryGainOfTheSameEntirePartlyMissingTubeHasOneTrueContinuousAngularNormalizationWithExactlyThePhysicalExponentialRateForEveryTimeR2
import C30RSeatEndsTheCommonMarkedMaterialMiddleOfAnActualPartlyMissingComponentSendsEveryGenuinePositiveNormalEventThroughTheOriginalClockWithItsOwnMeasuredMultiplierR2
open Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff Interval
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The period is for the angular action *actually stored in this counted end*.
The normal multiplier is determined in the original four-metric, independent of
both the angular mark and the normalization of its two real null legs. -/
theorem a_positive_angular_return_of_the_same_wholly_attained_counted_end_has_one_mark_and_gauge_independent_strictly_expanding_normal_multiplier
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (x:SpaceModel)(xR:H.R<‖x‖)(c:edgeComponents R.sectionSet)
 (φ:↥c.val→H.originalPhysicalSeparatedDoubleSurface)(op:IsOpen (range φ))(kn:IsConnected (range φ))
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (D:PhysicalReferenceForOneOriginalMark R c)(reg:OriginalAttainedMarkedPhysicalCountingSource R c φ B D)
 (T:ℝ)(tp:0<T)(period:∀y,D.P.eval T y=y):
 (∀s y,φ (D.P.eval s y)=H.originalDoubleKillingLabel s (φ y)) ∧
 ∃a:ℝ,1<a ∧ ∀y,∀u:ℝ,0<u→
 let m:=φ y;let q:=m.val.point;let L:=H.framePush T q
 L ((B m).gaugedOutgoing u)=a • (B m).gaugedOutgoing u ∧
 L ((B m).gaugedIncoming u)=a⁻¹ • (B m).gaugedIncoming u ∧
 2*H.g q (L ((B m).gaugedOutgoing u)) ((B m).gaugedIncoming u)=a:=by
 classical
 obtain ⟨_,_,_,_,_,_,_,P,_,_,_,_,peq,_,_,_,_,act,_⟩:=reg
 have equiv(s:ℝ)(y:↥c.val):φ (D.P.eval s y)=H.originalDoubleKillingLabel s (φ y):=by rw [peq];exact act s y
 have fixed(m:H.originalPhysicalSeparatedDoubleSurface)(hm:m∈range φ):H.originalDoubleKillingLabel T m=m:=by
   obtain ⟨y,rfl⟩:=hm
   rw [←equiv T y,period]
 let W:=range φ
 let a:=fun z:↥W=>2*H.g z.val.val.point (H.framePush T z.val.val.point ((B z.val).gaugedOutgoing 1)) ((B z.val).gaugedIncoming 1)
 obtain ⟨_,gt,st⟩:=on_every_open_pointwise_returning_region_of_actual_material_origins_the_gauge_independent_outgoing_multiplier_is_locally_constant_and_strictly_greater_than_one H x xR B T tp W op fixed
 obtain ⟨m,hm⟩:=kn.nonempty
 let z₀:↥W:=⟨m,hm⟩
 letI :PreconnectedSpace ↥W:=isPreconnected_iff_preconnectedSpace.mp kn.isPreconnected
 refine ⟨equiv,a z₀,gt z₀,?_⟩
 intro y u hu
 let z:↥W:=⟨φ y,mem_range_self y⟩
 have cf:a z=a z₀:=st univ isPreconnected_univ z (mem_univ _) z₀ (mem_univ _)
 obtain ⟨b,_,all⟩:=every_materially_returned_original_corner_point_has_one_gauge_independent_physical_normal_multiplier_strictly_above_one H x xR B (φ y) T tp (fixed _ z.property)
 have ea:b=a z₀:=((all 1 one_pos).2.2).symm.trans cf
 simpa only [←ea] using all u hu

/-- The physical boost is balanced by averaging its measured logarithmic
gain over that same positive time.  This is a smooth normalization on the
original angular material region, not an assumed eigenfunction, round
sphere, or additional choice of material label. -/
theorem the_same_wholly_attained_counted_angular_period_pays_a_positive_exact_all_time_physical_boost_and_a_smooth_gauge_on_its_original_material_angle
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (x:SpaceModel)(xR:H.R<‖x‖)(c:edgeComponents R.sectionSet)
 (φ:↥c.val→H.originalPhysicalSeparatedDoubleSurface)(emb:IsOpenEmbedding φ)
 (kc:IsCompact (range φ))(kn:IsConnected (range φ))
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (D:PhysicalReferenceForOneOriginalMark R c)(reg:OriginalAttainedMarkedPhysicalCountingSource R c φ B D)
 (T:ℝ)(tp:0<T)(period:∀y,D.P.eval T y=y):
 let X:=H.originalPhysicalSeparatedDoubleSurface;let I:=𝓘(ℝ,ℝ×ℝ)
 ∃ch:ChartedSpace (ℝ×ℝ) X,letI :ChartedSpace (ℝ×ℝ) X:=ch
 ∃(h:X→ℝ)(a:ℝ),let κ:=Real.log a/T
 let g:=theGenuineMarkedMiddleGain B h
 let w:=fun m:X=>(∫s in (0:ℝ)..T,Real.log (g s m))/T
 IsManifold I ∞ X ∧ (∀m,0<h m) ∧ 1<a ∧ 0<κ ∧
 (∀m∈range φ,ContMDiffAt I RModel ∞ w m) ∧
 (∀s y,g s (φ y)*Real.exp (w (φ (D.P.eval s y))-w (φ y))=Real.exp (κ*s)) ∧
 ∀s y,∀A B':ℝ,let p:=fun (m:X)(u v:ℝ)=>H.actualExpBase (m.val.point,
   (u*Real.exp (-w m)) • (B m).gaugedOutgoing (h m)+(v*Real.exp (w m)) • (B m).gaugedIncoming (h m))
 p (φ y) A B'∈H.outside→H.flow.eval s (p (φ y) A B')=
 p (φ (D.P.eval s y)) (Real.exp (κ*s)*A) (Real.exp (-(κ*s))*B'):=by
 classical
 intro X I
 let P:=H.originalDoubleKillingLabel
 let q:=fun m:X=>m.val.point
 obtain ⟨eqv,a,gt,reads⟩:=a_positive_angular_return_of_the_same_wholly_attained_counted_end_has_one_mark_and_gauge_independent_strictly_expanding_normal_multiplier R x xR c φ emb.isOpen_range kn B D reg T tp period
 obtain ⟨ch,O,_,h,man,qs,ps,_,oo,around,_,hp,_,sys,axes⟩:=
    there_is_a_single_physical_moving_boost_system_with_two_smooth_observer_normalized_axis_fields_on_an_open_region_containing_any_original_compact_material_family H (range φ) kc B
 letI :ChartedSpace (ℝ×ℝ) X:=ch
 letI :IsManifold I ∞ X:=man
 let V:=q ⁻¹' O
 let W:=range φ
 let g:=theGenuineMarkedMiddleGain B h
 let k:=fun m:X=>(B m).gaugedOutgoing (h m)
 let n:=fun m:X=>(B m).gaugedIncoming (h m)
 let κ:=Real.log a/T
 let w:=fun m:X=>(∫s in (0:ℝ)..T,Real.log (g s m))/T
 have wv(m:X)(hm:m∈W):m∈V:=around ⟨m,hm,rfl⟩
 have inv(s:ℝ)(m:X)(hm:m∈W):P s m∈W:=by obtain ⟨y,rfl⟩:=hm;exact ⟨_,eqv s y⟩
 have joint:=the_actual_measured_stationary_normal_gain_is_jointly_smooth_where_its_source_and_recipient_lie_in_the_one_physical_observer_footprint H q P k n V qs ps (fun _ _=>rfl) (fun m hm=>(axes m hm).1)
 have smooth(z:ℝ×X)(hz:z.2∈W):ContMDiffAt (RModel.prod I) RModel ∞ (fun z:ℝ×X=>g z.1 z.2) z:=joint z (wv _ hz) (wv _ (inv _ _ hz))
 obtain ⟨gp,_,mul,fly⟩:=on_the_actual_attained_material_middle_every_exterior_value_of_its_registered_normal_exponential_translates_with_the_true_stationary_clock_and_measured_gain B h hp sys
 have smw(m:X)(hm:m∈W):ContMDiffAt I RModel ∞ w m:=
   one_true_positive_normal_scale_smooth_on_an_open_angular_room_has_a_smooth_finite_time_mean_on_that_same_room T tp (fun z:ℝ×X=>g z.1 z.2) W emb.isOpen_range (fun s _ z _=>gp s z) (fun s _ z hz=>smooth (s,z) hz) m hm
 have gc:Continuous (fun z:ℝ×↥c.val=>g z.1 (φ z.2)):=by
   rw [continuous_iff_continuousAt];intro z
   let trans:ℝ×↥c.val→ℝ×X:=fun u=>(u.1,φ u.2)
   let gain:ℝ×X→ℝ:=fun v=>g v.1 v.2
   have inside:ContinuousAt trans z:=(continuous_fst.prodMk (emb.continuous.comp continuous_snd)).continuousAt
   have inOuter:ContinuousAt gain (trans z):=(smooth _ (mem_range_self _)).continuousAt
   change ContinuousAt (gain∘trans) z
   exact Filter.Tendsto.comp inOuter inside
 have law(s t:ℝ)(y:↥c.val):g (s+t) (φ y)=g t (φ y)*g s (φ (D.P.eval t y)):=by rw [eqv];exact mul s t _
 have price(y:↥c.val):g T (φ y)=a:=by
   change 2*H.g (P T (φ y)).val.point (H.framePush T (q (φ y)) (k (φ y))) (n (P T (φ y)))=a
   have fx:P T (φ y)=φ y:=(eqv T y).symm.trans (congrArg φ (period y))
   rw [fx]
   exact (reads y (h (φ y)) (hp _)).2.2
 have rate:= (one_true_continuous_positive_stationary_gain_with_its_own_normal_period_price_has_an_exact_exponential_angular_normalization_on_the_same_original_component D.P.eval (fun s y=>g s (φ y)) gc (fun s y=>gp s _) law T a tp price).2
 refine ⟨ch,h,a,man,hp,gt,div_pos (Real.log_pos gt) tp,smw,rate,?_⟩
 intro s y A B' p inDOC
 let m:=φ y;let j:=φ (D.P.eval s y)
 have hit:P s m=j:=(eqv s y).symm
 have eq:g s m*Real.exp (w j-w m)=Real.exp (κ*s):=rate s y
 have first:g s m*(A*Real.exp (-w m))=(Real.exp (κ*s)*A)*Real.exp (-w j):=by
   rw [←eq,show w j-w m=w j+(-w m) by ring,Real.exp_add,Real.exp_neg (w j)]
   field_simp <;> ring
 have second:B'*Real.exp (w m)/g s m=(Real.exp (-(κ*s))*B')*Real.exp (w j):=by
   rw [Real.exp_neg (κ*s),←eq,Real.exp_sub]
   field_simp [(gp s m).ne'] <;> ring
 have move:=fly s m (A*Real.exp (-w m)) (B'*Real.exp (w m)) inDOC
 change H.flow.eval s (p m A B')=p j (Real.exp (κ*s)*A) (Real.exp (-(κ*s))*B')
 let j₀:=fun (m:X)(A B':ℝ)=>H.actualExpBase (q m,A • k m+B' • n m)
 change H.flow.eval s (j₀ m (A*Real.exp (-w m)) (B'*Real.exp (w m)))=
    j₀ (P s m) (g s m*(A*Real.exp (-w m))) (B'*Real.exp (w m)/g s m) at move
 rw [hit,first,second] at move
 exact move
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_positive_angular_return_of_the_same_wholly_attained_counted_end_has_one_mark_and_gauge_independent_strictly_expanding_normal_multiplier
#print axioms EMClassification.C30RSeatEnds.the_same_wholly_attained_counted_angular_period_pays_a_positive_exact_all_time_physical_boost_and_a_smooth_gauge_on_its_original_material_angle
