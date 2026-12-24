import C30RSeatEndsTheTwoActuallyCountedMixedClockPacketsKeepTheGenuineAngularBoostForAllRealTimesInsideTheirOwnSharpFieldsAndChosenCap
import C30RSeatEndsEachRetainedOriginalTerminalModelOfTheSameFourPhysicalClocksCanBeEnrichedByItsActualCanonicalFullSharpFamilyInPlaceWithoutRechoosingTheExtremeAngle
import C30RSeatEndsTheEntireOrdinaryPositiveGravityHorizonCarriesTheSharpDeformationAtItsActualClockZeroRatioAndAllTrueTimeTranslatesOnOneFiniteOriginalAngularAtlasR2
import C30RSeatEndsTheTwoGenuineMixedClockPacketsInstallTheCanonicalSharpFamilyOnTheSameFinitePhysicalRindlerRoomsAndRetainTheVerySameCapAndZeroTimeEventsR3
import C30RTod5EachActualCountedPhysicalTerminalLabelSuppliesOneLiteralClockRealCapModelAndAngularTravelPhaseWithoutReselectingItsGeometry
namespace EMClassification.C30RSeatEnds
open Tod3.ChartCovariance
open Set Filter Function Topology ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinObstruction.C30RSeatSpin Tod3.Recovery
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
def OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(R:OriginalC30RSignedDegreeSection H)
 (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(c:edgeComponents R.sectionSet)(D:PhysicalReferenceForOneOriginalMark R c)
 (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
 (cCh:ChartedSpace (ℝ×ℝ) ↥c.val)(time:M→ℝ)(zeroCut:ℝ→↥c.val→M):Prop:=
 (∃(up:Bool)(_ :∀p∈c.val,p.val.point∈if up then H.Hplus else H.Hminus)
   (T:ℝ)(_ :0<T)(_ :∀p∈c.val,P T p=p)(ch:ChartedSpace (ℝ×ℝ) ↥c.val)(_ :cCh=ch)(κ:ℝ)
   (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(z:ℝ×↥c.val)→TVec (V z)),
   let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • N w)
   ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N κ ∧
   (∀v:↥(Ioo (0:ℝ) D.a)×↥c.val,∃h:J v.1.val (0,v.2)∈H.outside,D.b v=H.actualOrbitProjection ⟨J v.1.val (0,v.2),h⟩) ∧
   ((κ=0 ∧ OriginalActualTerminalZeroCutRetainsItsSameNormalizedChargedFieldsAndItsWholeSharpMetricFamilyOnThatIdenticalExtremeEnd Qe R c D up ch J time zeroCut) ∨
    (0<κ ∧ OriginalPhysicalPositiveGravityRindlerFieldsOfThisSpecificOrdinaryTerminalClockAndItsZeroCut R c e up κ T ch J time zeroCut ∧ (letI:=ch; OriginalFiniteFullSharpOrdinaryRindlerFamilyAtItsExactSourceAndAllRealTimes H adm Qe J κ T)))) ∨
 ((¬∃up:Bool,∀p∈c.val,p.val.point∈if up then H.Hplus else H.Hminus) ∧
  ∃(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))(U:Set (edgeOf R.sectionSet))
    (b:U→H.originalPhysicalSeparatedDoubleSurface)(B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val),
   IsOpen U ∧ doubleEdgeOf R⊆U ∧ NativeMixedLabelDynamics R P k U b ∧
   OriginalConcreteSourceOfItsMarkedComponent R P U b B c D ∧
   ((∃contained:c.val⊆U,let φ:↥c.val→H.originalPhysicalSeparatedDoubleSurface:=fun y=>b ⟨y.val,contained y.property⟩
      IsOpenEmbedding φ ∧ OriginalAttainedMarkedPhysicalCountingSource R c φ B D ∧
      OriginalMixedTerminalKeepsItsFullCanonicalSharpBookAndTheLiteralMarkedStationaryFlowOfAllRealTimesOnItsActualPositiveSquare H adm Qe D.P (fun y:↥c.val=>(⟨φ y,mem_range_self y⟩:Set.range φ)) time zeroCut) ∨
    ((c.val∩U).Nonempty ∧ (c.val\U).Nonempty ∧
      OriginalMixedTerminalKeepsItsFullCanonicalSharpBookAndTheLiteralMarkedStationaryFlowOfAllRealTimesOnItsActualPositiveSquare H adm Qe D.P (id:↥c.val→↥c.val) time zeroCut)))

theorem each_true_canonical_rim_keeps_the_literal_angular_manifold_of_its_ordinary_clock_and_the_true_marked_all_time_boost_of_every_mixed_material_packet
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 (Qe:ActualNormalizedErnstPotentials H)(aeq:adm.electric=Qe.a)(beq:adm.magnetic=Qe.b)(teq:adm.twist=Qe.ψ)
 (R:OriginalC30RSignedDegreeSection H)
 [ChartedSpace RealAnglePlane (edgeOf R.sectionSet)][IsManifold 𝓘(ℝ,RealAnglePlane) ∞ (edgeOf R.sectionSet)]
 (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
 (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (uo:IsOpen U)(du:doubleEdgeOf R⊆U)(ui:∀s y,P s y∈U↔y∈U)
 (dyn:NativeMixedLabelDynamics R P k U b)
 (act:∀u:U,∀s,∀z:U,z.val=P s u.val→b z=H.originalDoubleKillingLabel s (b u))
 (c:edgeComponents R.sectionSet)[CompactSpace ↥c.val][Nonempty ↥c.val][T2Space ↥c.val][SecondCountableTopology ↥c.val]
 (D₀ D:PhysicalReferenceForOneOriginalMark R c)(owned:OriginalConcreteSourceOfItsMarkedComponent R P U b B c D)
 (periods:∃p>0,∀y∈c.val,P p y=y)
 (ord:∀y:edgeOf R.sectionSet,y∉doubleEdgeOf R→witnessedPhysicalAngularReader (fun z:edgeOf R.sectionSet=>z.val.point) y)
 (missing:(¬∃up:Bool,∀p∈c.val,p.val.point∈(if up then H.Hplus else H.Hminus))→¬c.val⊆U→
   OriginalOwnedFutureMeasuredPartialEndModel R c P k U b B D₀ ∧ C30RTod5ActualMeasuredPartialMiddleTag R c U b)
 (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))(a:ℝ)(ap:0<a)(ad:a<D.a)
 (et:e.target=Ioi (-Real.log a)×ˢ(univ:Set ↥c.val))
 (closed:∀s> -Real.log a,IsClosed (e.symm '' (Ici s×ˢ(univ:Set ↥c.val))))
 (er:∀s> -Real.log a,∀y:↥c.val,∃r:↥(Ioo (0:ℝ) D.a),r.val=Real.exp (-s)∧e.symm (s,y)=D.b (r,y))
 (kind:ActualNormalizedOrdinaryBranchWithGenuineCompleteExtremeModelAndClock R P c D e ∨
  ((¬∃up:Bool,∀y∈c.val,y.val.point∈(if up then H.Hplus else H.Hminus)) ∧ D=D₀))
 {Idx:Type*}(C:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) Idx)(i:Idx)
 (room:(C.room i:Set (OrbitSpace H.flow H.outside))=e.source)(dep:C.depth i=(fun q=>(e q).1))
 (x:SpaceModel)(xR:H.R<‖x‖) :
 ∃ W:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥c.val) C i,∃write:ℝ→↥c.val→M,
   OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P c D e W.time.t write ∧
   ((∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z)→OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport adm Qe R P c D e W.charted W.time.t write) ∧
   C30RTod5ActualCapRecipeAtTheExactPhysicalEndOfThisRegisteredClock W write ∧
   ∀s>W.cut,∀y,∃hp:write s y∈H.outside,W.chart.symm (s,y)=H.actualOrbitProjection ⟨write s y,hp⟩ ∧ W.time.t (write s y)=0:=by
 classical
 letI:MeasurableSpace ↥c.val:=borel _
 letI:BorelSpace ↥c.val:=⟨rfl⟩
 rcases kind with plain|⟨no,unchanged⟩
 · obtain ⟨up,sg,T,Tp,pt,ch,κ,u,V,N,nn,model,native,base,recut,rooms,extreme⟩:=plain
   let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V w,r • N w)
   by_cases hκ:κ=0
   · obtain ⟨W,pch,write,phys,event⟩:=
       the_one_stationary_extreme_terminal_packet_retains_its_same_positive_solenoidal_density_corotating_material_family_and_the_all_order_fields_for_its_actual_glued_time_and_zero_section adm R c D up e ch J (extreme hκ) model.2.1 C i room dep
     have A:=c30rTod5_one_fixed_original_ordinary_terminal_clock_reads_its_shape_and_its_angular_phase_from_the_very_same_physical_model
       adm R P c D up T κ nn ch u V N model W pch write (fun _=>phys)
     have enrich(cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z):
         OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport adm Qe R P c D e W.charted W.time.t write:=by
       left
       refine ⟨up,sg,T,Tp,pt,ch,pch,κ,u,V,N,model,base,Or.inl ⟨hκ,?_⟩⟩
       subst κ
       letI:ChartedSpace (ℝ×ℝ) ↥c.val:=ch
       letI:IsManifold PC ∞ ↥c.val:=model.2.1
       obtain ⟨A,owns,g,sg',pg,eg,A₀,neg,bal,gs,gp,pde,tuned,station,rad,Wv,Φ,wr,sm,init,ic,grp,inv,iso,per,static,motions,flow,lim,rates,clock,cut⟩:=phys
       let Γ:=fun y=>(-A₀)⁻¹*g y
       have sharp:=the_genuine_extreme_end_of_the_original_metric_after_the_whole_Ernst_deformation_has_the_predicted_same_scaled_normal_form_and_sharp_angular_screen_with_uniform_all_order_errors_at_all_times adm Qe aeq beq teq R c up ⟨T,Tp,pt⟩ T Tp D ch u V N model cycles A owns Γ gs gp pde rad Wv Φ wr sm init ic grp inv iso per station motions.2.1 static
       exact ⟨A,owns,g,sg',pg,eg,A₀,neg,bal,gs,gp,pde,tuned,station,rad,Wv,Φ,wr,sm,init,ic,grp,inv,iso,per,static,motions,flow,lim,rates,clock,cut,sharp⟩
     refine ⟨W,write,Or.inl ⟨up,sg,T,Tp,pt,ch,κ,u,V,N,model,base,Or.inl ⟨hκ,phys⟩⟩,enrich,?_,event⟩
     refine ⟨κ,nn,?_⟩
     intro _ _ _ _
     obtain ⟨B,hB,_⟩:=A
     exact ⟨B,hB⟩
   · have κp:0<κ:=lt_of_le_of_ne nn (Ne.symm hκ)
     let L:SpaceTimeModel≃L[ℝ]C30RTod5GaussianChartModel:=ContinuousLinearEquiv.ofFinrankEq (by simp [SpaceTimeModel,C30RTod5GaussianChartModel,Module.finrank_prod])
     obtain ⟨W,pch,phys,event⟩:=
       the_clock_zero_rim_of_this_single_genuine_positive_gaussian_writer_carries_its_own_sharp_metric_and_faraday_model_and_its_exact_physical_time_at_every_real_material_time adm C i R c up T κ Tp κp D ch u V N model L e a ap ad room dep et closed er base rooms
     let cut:ℝ→↥c.val→M:=fun s y=>J ((κ/2)*Real.exp (-s)^2) (-((2*s-Real.log (κ/2))/(2*κ)),y)
     have A:=c30rTod5_one_fixed_original_ordinary_terminal_clock_reads_its_shape_and_its_angular_phase_from_the_very_same_physical_model
       adm R P c D up T κ nn ch u V N model W pch cut (fun h=> (hκ h).elim)
     have ext:=the_complete_actual_ordinary_positive_gravity_end_pays_uniform_sharp_metric_prices_on_its_genuine_zero_time_slice_and_every_stationary_translate_at_its_correct_material_normal_ratio adm Qe aeq beq teq R c up T Tp D ch u V N κ κp model
     refine ⟨W,cut,Or.inl ⟨up,sg,T,Tp,pt,ch,κ,u,V,N,model,base,Or.inr ⟨κp,phys⟩⟩,(fun _=>Or.inl ⟨up,sg,T,Tp,pt,ch,pch,κ,u,V,N,model,base,Or.inr ⟨κp,phys,ext⟩⟩),?_,?_⟩
     · refine ⟨κ,nn,?_⟩
       intro _ _ _ _
       obtain ⟨B,hB,_⟩:=A
       exact ⟨B,hB⟩
     · intro s hs y
       obtain ⟨hp,hq,h0,_⟩:=event s hs y
       exact ⟨hp,hq,h0⟩
 · have keep:=owned
   rcases owned with ⟨up,sg,_⟩|⟨all,reg⟩|⟨hit,miss,old⟩
   · exact (no ⟨up,sg⟩).elim
   · let φ:↥c.val→H.originalPhysicalSeparatedDoubleSurface:=fun y=>b ⟨y.val,all y.property⟩
     obtain ⟨emb,kc,kn,eq⟩:=the_actual_zero_time_reference_of_a_wholly_attained_counted_component_uses_exactly_the_original_measured_angular_action_at_every_real_time R dyn ui act c all B D reg
     obtain ⟨T,Tp,pt⟩:=periods
     have fix:∀y,D.P.eval T y=y:=fun y=>Subtype.ext ((eq T y).trans (pt y.val y.property))
     have pc:Continuous (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2):=by
       have c':Continuous (fun z:ℝ×↥c.val=>P z.1 z.2.val):=dyn.motion.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
       exact (c'.congr (fun z=>(eq z.1 z.2).symm)).subtype_mk (fun z=>(D.P.eval z.1 z.2).property)
     obtain ⟨W,h,w,phys,sharp,cap,_,event⟩:=
       the_wholly_attained_end_preserves_its_actual_marked_all_real_time_boost_inside_its_same_full_sharp_metric_and_named_cap_on_the_original_cut adm Qe aeq beq teq C i R x xR c φ emb kc kn B D reg T Tp fix pc e room dep a ap ad et closed er
     exact ⟨W,_,Or.inr ⟨no,k,U,b,B,uo,du,dyn,keep,Or.inl ⟨all,emb,reg,phys⟩⟩,(fun _=>Or.inr ⟨no,k,U,b,B,uo,du,dyn,keep,Or.inl ⟨all,emb,reg,sharp⟩⟩),cap,event⟩
   · have incomplete:¬c.val⊆U:=by
       rintro v
       obtain ⟨z,hz,uz⟩:=miss
       exact uz (v hz)
     obtain ⟨partialModel,tag⟩:=missing no incomplete
     have same:OriginalOwnedFutureMeasuredPartialEndModel R c P k U b B D:=unchanged.symm ▸ partialModel
     obtain ⟨W,G,phys,sharp,cap,_,event⟩:=
       the_partly_missing_end_preserves_its_actual_marked_all_real_time_boost_inside_its_same_full_sharp_metric_and_named_cap_on_the_original_cut adm Qe aeq beq teq R c P k U b B D same tag ord C i e room dep a ap ad et closed er
     exact ⟨W,_,Or.inr ⟨no,k,U,b,B,uo,du,dyn,keep,Or.inr ⟨hit,miss,phys⟩⟩,(fun _=>Or.inr ⟨no,k,U,b,B,uo,du,dyn,keep,Or.inr ⟨hit,miss,sharp⟩⟩),cap,event⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_true_canonical_rim_keeps_the_literal_angular_manifold_of_its_ordinary_clock_and_the_true_marked_all_time_boost_of_every_mixed_material_packet