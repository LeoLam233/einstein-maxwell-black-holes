import C30RSeatEndsTheSameChosenSmoothGaugeOfTheWholeOriginalPartlyMissingTubeRetainsBothPhysicalLegsAtEveryMeasuredMiddleLabelForItsActualPositiveReference
import C30RSeatEndsTheSamePositiveOnlyBalancedSpacetimeReferenceAlreadyMakesItsZeroTimeQuotientLocallyHomeomorphicWithoutAPhysicalOriginOrABoundedRecutClockR4
import C30RSeatEndsTheSameChosenOrdinaryArmsAndActualReachedMiddleOfAPartlyMissingEndGivePositiveFourDimensionalInverseGermsAtEveryOneOfTheirOriginalAngularLabels
import C30RSeatEndsTheRealOriginalCountingPacketRetainsTheIdenticalMaterialRadiiHeightSourceAndReferenceForTheOrientedBranchSum
import C30RSeatEndsEachOriginalArmOfThePartlyMissingEndHasOnlyOneMeetingOfItsTrueMaterialStationaryLogarithmWithTheClosedPhysicalSectionAtEverySufficientlySmallProductRadiusR3
import C30RSeatEndsTheExactSeparatedMaterialSectionGermsGlueOnOneUniformPositiveWidthOfTheSameBalancedPhysicalComponentAndKeepEveryTrueSourceNearItsOwnOriginalMarkR2
import C30RSeatEndsTheEntireBalancedReferenceOfThePartlyMissingOriginalComponentRetainsItsTwoObservedPhysicalMiddleNormalsAndTheSameOldOrdinaryArmGraphs
import C30RSeatEndsTheCompactMiddleOfTheSameMarkedPartlyMissingComponentHasItsOriginalOpenMaterialLabelsItsExactDoubleVerticesAndSignedInverseAlongAllFiniteAxisPointsR2
import C30RSeatEndsEveryRealMiddleNormalRayOnItsActualCompactBodyIsAnOrderedExteriorFibreAtEverySignedLogRatioUsingOnlyTheRealReturnOfThatSamePartlyMissingComponentR2
import C30RSeatEndsTheAllTimeStationaryOrbitOfTheWholeBalancedReferenceIsLiterallyTheOldMeasuredNormalFlightAtEveryReachedAngleOfTheSamePartlyMissingEndR2
import C30RSeatEndsEachReachedOpenPieceOfAPartlyMissingComponentHasItsOwnPhysicalSectionGraphAtEveryRealOrdinaryOrDoubleMarkWithTrueSelectedSourceExhaustion
import C30RSeatEndsTheLocalRootAtAReachedTrueMarkAndTheOriginalOrdinaryArmBothGiveOneSelectedCutGermOverTheWholeTrueAngleAndItsExactUnboundedStationaryRecutR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => (ℝ×ℝ)

def ActualSelectedPartialNormalWriterWithItsActualNativeAngularGauge {H:ClassificationInput (M:=M) (S:=S)} [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
    (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
    (K V:Bool→Set (edgeOf R.sectionSet))(T a:ℝ)(A:Bool→Set ↥c.val)(W:Set ↥c.val)(F₀:StationaryFlow ↥c.val)(chosen:Ω×↥c.val→M):Prop:=
    ∃(Uread:∀s:Bool,↥(V s)→Set ↥(V s))(write:∀s:Bool,↥(V s)→Ω×↥(V s)→M),
      (∀s,IsCompact (K s) ∧ K s⊆V s ∧ IsOpen (V s) ∧
        (∀y∈V s,y.val.point∈(if s then H.Hplus else H.Hminus)) ∧
        ∃(vc:V s⊆c.val)(inv:∀t y,y∈V s→P t y∈V s),
          let w:↥(V s)→↥c.val:=fun y=>⟨y.val,vc y.property⟩
          ActualNamedRegisteredOriginalArmWithAllPhysicalFlights R P k U b s (V s) inv T a B h (w ⁻¹' (closure (A s)∩closure W)) (Uread s) (write s) ∧
          ActualOneNamedMaterialArmWithItsTwoSidedSourceAndExhaustiveSmoothOldSectionRoots R P k U b s (V s) inv T a B h (w ⁻¹' (closure (A s)∩closure W)) (Uread s) (write s) ∧
          ActualNamedPositiveProductRadiusCutWithItsLiteralRegisteredReaders R P k U b s (V s) inv T a (Uread s) (write s)) ∧
      let ι:↥c.val→edgeOf R.sectionSet:=Subtype.val
      let D:=originalMixedNormalPatchRoom ι A W V Uread
      let J:=originalMixedNormalPatchEvent ι V write (partialMaterialMiddleFlight R c U b B h)
      ∃(reader:↥c.val→OriginalMixedNormalPatchIndex V)(F:Finset ↥c.val)(K':↥c.val→Set ↥c.val)(ε:ℝ)(f:Ω×↥c.val→M),
        0<ε ∧ (∀i,IsCompact (K' i) ∧ K' i⊆D (reader i)) ∧ (∀y:↥c.val,∃i∈F,y∈interior (K' i)) ∧
        (∀n:Ω,0<n.1→n.1<ε→0<n.2→n.2<ε→
          (∀y:↥c.val,f (n,y)∈H.outside) ∧ ∀i∈F,∀y∈K' i,f (n,y)=J (reader i) (n,y)) ∧
        (∀j y,y∈D j→∀ᶠ z:Ω×↥c.val in 𝓝 (0,y),0<z.1.1→0<z.1.2→f z=J j z) ∧
        ∃g:ℝ→↥c.val→ℝ,(∀s y,0<g s y) ∧ (∀y,g 0 y=1) ∧ (∀y,g T y=a) ∧
          (∀s t y,g (s+t) y=g t y*g s (F₀.eval t y)) ∧ (∀s y,sameStationaryNormalFibre H.flow.eval F₀.eval f s y (g s y)) ∧
            ActualSameTimedDiagonalOrbitReference H F₀.eval f g ε ∧ Continuous (fun z:ℝ×↥c.val=>g z.1 z.2) ∧
            ∃w:↥c.val→ℝ,Continuous w ∧ (∀s y,g s y*Real.exp (w (F₀.eval s y)-w y)=Real.exp ((Real.log a/T)*s)) ∧
               (∀up:Bool,∃(av:A up⊆ι ⁻¹' V up)(ch:ChartedSpace Ω ↥(V up)),letI:ChartedSpace Ω ↥(V up):=ch
                 let I:=𝓘(ℝ,Ω);let q:=fun y:↥(V up)=>y.val.val.point
                 IsManifold I ∞ ↥(V up) ∧ ContMDiff I STModel ∞ q ∧
                 (∀y:↥(V up),∀l:Ω,l≠0→0<H.actualOrdinarySectionForm q y l l) ∧
                 ∃u:↥(V up)→ℝ,ContMDiff I RModel ∞ u ∧ ∀y:↥c.val,∀hy:y∈A up,w y=u ⟨y.val,av hy⟩) ∧
               (let X:=H.originalPhysicalSeparatedDoubleSurface
                ∃(ch:ChartedSpace Ω X)(O:Set X)(u:X→ℝ),letI:ChartedSpace Ω X:=ch
                 let I:=𝓘(ℝ,Ω);let q:=fun m:X=>m.val.point
                 IsManifold I ∞ X ∧ ContMDiff I STModel ∞ q ∧
                 (∀p:X,∀v:Ω,v≠0→0<H.g (q p) (mfderiv I STModel q p v) (mfderiv I STModel q p v)) ∧
                 IsOpen O ∧ (∀m∈O,ContMDiffAt I RModel ∞ u m) ∧
                 ∀y:↥c.val,∀hy:y∈W,∃hu:y.val∈U,b ⟨y.val,hu⟩∈O ∧ w y=u (b ⟨y.val,hu⟩)) ∧
              let κ:=Real.log a/T;let price:=fun y:↥c.val=>Real.exp (-w y)
              let G:=fun z:Ω×↥c.val=>f (trueNormalFibreMove (price z.2) z.1,z.2)
              chosen=G ∧ ∃d>0,(∀n∈truePositiveNormalSquare d,∀y,G (n,y)∈H.outside ∧ ContinuousAt G (n,y)) ∧
                (∀s:ℝ,∀n∈truePositiveNormalSquare d,clockedOriginalNormalMove κ s n∈truePositiveNormalSquare d→∀y,
                   H.flow.eval s (G (n,y))=G (clockedOriginalNormalMove κ s n,F₀.eval s y)) ∧
                ∀n∈truePositiveNormalSquare d,∀y:↥c.val,let r:=Real.sqrt (n.1*n.2);let t:=Real.log (n.1/r)/κ
                  0<r ∧ r<d ∧ G (n,y)=H.flow.eval t (G ((r,r),F₀.eval (-t) y))

def ActualCountedPartialReferenceRemembersItsOwnCanonicalAngularGauge {H:ClassificationInput (M:=M) (S:=S)} [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
    (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (K V:Bool→Set (edgeOf R.sectionSet))(T a:ℝ)(F:StationaryFlow ↥c.val)(G:Ω×↥c.val→M):Prop:=
    let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point
    (∀s y,(F.eval s y).val=P s y.val) ∧
      ∃A:Bool→Set ↥c.val,∃W:Set ↥c.val,
      (∀i,IsOpen (A i) ∧ Subtype.val ⁻¹' K i⊆A i ∧ closure (A i)⊆Subtype.val ⁻¹' V i ∧
        IsCompact (closure (A i)) ∧ ∀s y,F.eval s y∈A i↔y∈A i) ∧ Disjoint (closure (A true)) (closure (A false)) ∧
      IsOpen W ∧ IsCompact (closure W) ∧ closure W⊆Subtype.val ⁻¹' U ∧ (∀s y,F.eval s y∈W↔y∈W) ∧
      (univ:Set ↥c.val)⊆A true∪(A false∪W) ∧
      ∃D L:Set X,IsOpen D ∧ IsCompact L ∧ closure D⊆L ∧
        (∀m:X,m∈D↔∃u:↥c.val,u∈W ∧ ∃h:u.val∈U,b ⟨u.val,h⟩=m) ∧
        (∀m:X,m∈L↔∃u:↥c.val,u∈closure W ∧ ∃h:u.val∈U,b ⟨u.val,h⟩=m) ∧
        (∀s m,m∈L→H.originalDoubleKillingLabel s m∈L) ∧
        ∃(O:Set M)(obs:(p:M)→TVec p)(h:X→ℝ),
          IsOpen O ∧ q '' L⊆O ∧ (∀m,0<h m) ∧ TrueMeasuredBoostSystem H B ∧
          (∀m,q m∈O→H.g (q m) (obs (q m)) ((B m).gaugedOutgoing (h m))= -1) ∧
          (let phase:=originalCornerNormalPhase q (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m))
           let J:=fun z:ℝ×ℝ×X=>H.actualExpBase (phase z.2.2 z.1 z.2.1)
           ∃δ>0,∀m∈L,∀a b:ℝ,|a|<δ→|b|<δ→MaterialRoomAt J (a,b,m)) ∧
          (∀m∈L,SameOriginalMaterialObserverLegReading H B h m) ∧
          ActualSelectedPartialNormalWriterWithItsActualNativeAngularGauge R c P k U b B h K V T a A W F G


/-- This result produces the marked, exhaustive positive cut at EVERY
angular label of a partially missing component, not just at its old
ordinary arms. Its orbit equation uses one and the same balanced G.
No given graph, sector exhaustion, global angular inverse of a recut,
or bound on the time of this section is an input. -/
theorem the_genuine_R20_section_simultaneously_chooses_the_counted_positive_reference_its_full_source_height_and_the_smooth_physical_angular_gauge_of_its_very_same_normal_writer
 (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel):
 ∃R:OriginalC30RSignedDegreeSection H,
  (∀q:OrbitSpace H.flow H.outside,∃z:R.sectionSet,H.actualOrbitProjection z.val=q) ∧
  let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
  ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
   IsOpen U ∧ doubleEdgeOf R⊆U ∧ NativeMixedLabelDynamics R P k U b ∧
   (∀m:U,∀n:X,H.OriginalSignedCutRayOrigin (k m.val).1 (k m.val).2 n.val↔n=b m) ∧
   (∀v:U,∀s,∀z:U,z.val=P s v.val→b z=H.originalDoubleKillingLabel s (b v)) ∧
   ∃B:(m:X)→H.ActualDoubleAxisMark m.val,∀c:edgeComponents R.sectionSet,(c.val∩U).Nonempty→(c.val\U).Nonempty→
    ∃(T a κ:ℝ)(F:StationaryFlow ↥c.val)(G:Ω×↥c.val→M)(d:ℝ),
      0<T ∧ 1<a ∧ 0<κ ∧ κ=Real.log a/T ∧ Real.exp (κ*T)=a ∧
      (∀s y,(F.eval s y).val=P s y.val) ∧ (∀y,F.eval T y=y) ∧ 0<d ∧
      (∀n∈truePositiveNormalSquare d,∀y:↥c.val,G (n,y)∈H.outside ∧ ContinuousAt G (n,y)) ∧
      (∀s:ℝ,∀n∈truePositiveNormalSquare d,clockedOriginalNormalMove κ s n∈truePositiveNormalSquare d→∀y,
          H.flow.eval s (G (n,y))=G (clockedOriginalNormalMove κ s n,F.eval s y)) ∧
      (∀n∈truePositiveNormalSquare d,∀y:↥c.val,let r:=Real.sqrt (n.1*n.2);let t:=Real.log (n.1/r)/κ
          0<r ∧ r<d ∧ G (n,y)=H.flow.eval t (G ((r,r),F.eval (-t) y))) ∧
      (∃K V:Bool→Set E,c.val⊆U∪(V true∪V false) ∧ c.val\U=K true∪K false ∧ Disjoint (K true) (K false) ∧ Disjoint (V true) (V false) ∧ ActualCountedPartialReferenceRemembersItsOwnCanonicalAngularGauge R c P k U b B K V T a F G) ∧
      (∀y:↥c.val,OriginalSelectedBalancedSectionGraphAt H R.sectionSet F G y y.val.val) ∧
      ∃ε>0,ε≤d ∧ ∃(h:ℝ×↥c.val→ℝ)(g:ℝ×↥c.val→M),
       ContinuousOn h (Ioo 0 ε×ˢuniv) ∧ ContinuousOn g (Ico 0 ε×ˢuniv) ∧
       (∀y,g (0,y)=y.val.val.point) ∧
       (∀z∈Ioo 0 ε×ˢuniv,g z=H.flow.eval (h z) (G ((z.1,z.1),F.eval (-(h z)) z.2)) ∧
         g z∈(Subtype.val:H.outside→M) '' R.sectionSet ∧ ∀t:ℝ,H.flow.eval t (G ((z.1,z.1),F.eval (-t) z.2))∈closure ((Subtype.val:H.outside→M) '' R.sectionSet) ↔ t=h z) ∧
       (∀y:↥c.val,∀N∈𝓝 y,∀a'>0,∀ᶠ l:ActualS1OriginalLabel H in 𝓝 y.val.val,∀q:H.outside,l.point=q.val→q∈R.sectionSet→∃r∈Ioo (0:ℝ) (min ε a'),∃u∈N,g (r,u)=q.val) ∧
       ∃D:PhysicalReferenceForOneOriginalMark R c,D.P=F ∧ D.h=h ∧ D.use≤ε ∧ D.a≤d ∧
         (∀z:↥(Ioo (0:ℝ) D.a)×↥c.val,∃p:H.actualOutsideOpen,p.val=G ((z.1.val,z.1.val),z.2) ∧ D.b z=H.actualOrbitProjection p) ∧
         (∀z:↥(Ioo (0:ℝ) D.a)×↥c.val,z.1.val<D.use→(D.g z).val=g (z.1.val,z.2)) :=by
 classical
 obtain ⟨R,onto,P,k,U,b,uo,du,iu,dyn,origin,carry,B,allC⟩:=
   the_same_canonically_normalized_reference_of_the_original_partly_missing_component_keeps_its_actual_two_measured_legs_together_with_the_smooth_angular_representatives H core z₀
 refine ⟨R,onto,P,k,U,b,uo,du,dyn,origin,carry,B,?_⟩
 intro c seen missed
 obtain ⟨T,a,κ,tp,gt,kp,rate,unit,period,fields,K,V,cover,sep,dk,dv,uniform⟩:=allC c seen missed
 obtain ⟨F,fr,A,W,sides,dis,wo,cc,wu,wi,allAngles,D,L,op,lc,dl,dread,lread,li,O,obs,h,oo,oo',hp,sys,measure,square,legs,old⟩:=uniform
 obtain ⟨Ur,write,pack,reader,tiles,K',ε,f,ep,ks,fcover,pay,views,g,gp,g0,gT,gc,clock,diag,ct,w,wc,normal,armRead,midRead,d,dp,inc,fly,each⟩:=old
 let G:=fun z:Ω×↥c.val=>f (trueNormalFibreMove (Real.exp (-w z.2)) z.1,z.2)
 have fixed(y:↥c.val):F.eval T y=y:=Subtype.ext ((fr T y).trans (period y.val y.property))
 subst κ
 have arms:∀s j,j∈A s→OriginalPositiveOldSectionGraphAt H R.sectionSet F G j j.val.val.point:=by
   intro s j aj
   obtain ⟨kc,kv,vo,ordinary,vc,inv,arm,_,roots⟩:=pack s
   have jV:j.val∈V s:=(sides s).2.2.1 (subset_closure aj)
   let i:V s:=⟨j.val,jV⟩
   have center:i∈Ur s i:=by
     obtain ⟨ch,man,_,_,_,_,_,_,_,_,_,_,views,_⟩:=arm
     letI :ChartedSpace Ω (V s):=ch
     letI :IsManifold 𝓘(ℝ,Ω) ∞ (V s):=man
     obtain ⟨d,l,v,_,_,_,_,_,_,m,_,ctr,_⟩:=views
     rw [←m];exact (ctr i).2
   let idx:OriginalMixedNormalPatchIndex V:=some ⟨s,i⟩
   have present: j∈originalMixedNormalPatchRoom (Subtype.val:↥c.val→_) A W V Ur idx:=by
     refine ⟨aj,?_⟩
     change originalMaterialOpenLift Subtype.val (V s) i j∈Ur s i
     rw [originalMaterialOpenLift_val Subtype.val (V s) i j jV];exact center
   let incl:↥(V s)→↥c.val:=fun z=>⟨z.val,vc z.property⟩
   have ic:Continuous incl:=continuous_subtype_val.subtype_mk _
   let fwd:=fun z:Ω×↥(V s)=>(z.1,incl z.2)
   have fC:Continuous fwd:=continuous_fst.prodMk (ic.comp continuous_snd)
   have atj:fwd (0,i)=(0,j):=rfl
   have ft:Tendsto fwd (𝓝 (0,i)) (𝓝 (0,j)):=atj ▸ fC.continuousAt.tendsto
   have ar:∀ᶠ z:Ω×(V s) in 𝓝 (0,i),0<z.1.1→0<z.1.2→f (z.1,incl z.2)=write s i z:=by
     filter_upwards [ft.eventually (views idx j present)] with z eq
     intro ap bp
     have hh:=eq ap bp
     change f (z.1,incl z.2)=write s i (z.1,originalMaterialOpenLift Subtype.val (V s) i (incl z.2)) at hh
     rw [originalMaterialOpenLift_val Subtype.val (V s) i (incl z.2) z.2.property] at hh
     exact hh
   exact every_original_finite_ordinary_arm_has_its_exhaustive_actual_degree_section_graph_in_the_full_component_angle_and_the_same_whole_tube_balanced_zero_time_reference R c P k U b s (V s) vc vo inv T a (Ur s) (write s) roots F fixed f w wc d dp i ar each
 refine ⟨T,a,Real.log a/T,F,G,d,tp,gt,kp,rfl,unit,fr,fixed,dp,inc,fly,each,?_,?_⟩
 · refine ⟨K,V,cover,sep,dk,dv,fr,A,W,sides,dis,wo,cc,wu,wi,allAngles,D,L,op,lc,dl,dread,lread,li,O,obs,h,oo,oo',hp,sys,measure,square,legs,Ur,write,pack,reader,tiles,K',ε,f,ep,ks,fcover,pay,views,g,gp,g0,gT,gc,clock,diag,ct,w,wc,normal,armRead,midRead,rfl,d,dp,inc,fly,each⟩
 let wm:W⊆Subtype.val ⁻¹' U:=subset_closure.trans wu
 let i:=fun m:↥W=>b ⟨m.val.val,wm m.property⟩
 have links:=the_open_reached_middle_of_the_same_marked_component_recognizes_its_true_origins_and_paid_signed_rooms_everywhere_on_both_finite_axes R c P k U b dyn origin W wo wu L lread B h hp T a gt fields square
 obtain ⟨embedding,origins,vec,axes⟩:=links
 have member(m:↥W):i m∈L:=(lread _).mpr ⟨m.val,subset_closure m.property,wm m.property,rfl⟩
 obtain ⟨η,ηp,past⟩:=the_measured_normals_on_the_actual_compact_middle_of_a_partly_missing_end_have_the_true_ordered_exterior_cylinder_for_all_logarithmic_times_with_their_same_old_angular_labels H L lc B h legs T a gt vec
 have kt:Real.log a/(Real.log a/T)=T:=by field_simp [tp.ne',(Real.log_pos gt).ne']
 have orbits:=every_reached_angular_mark_of_the_same_balanced_partial_component_reads_all_its_stationary_log_times_in_the_actual_observer_normal_exponential R c U b B h W wo wm F f w wc (Real.log a/T) T a d gt kp kt dp fixed (fun m=>vec _ (member m))
   (fun y hy=>views none y hy) each
 let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point
 let phase:=originalCornerNormalPhase q (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m))
 let J:=fun (r s:ℝ)(m:↥W)=>H.actualExpBase (phase (i m) (r*Real.exp (s+(-w m.val))) (r*Real.exp (-(s+(-w m.val)))))
 have out(r:ℝ)(rr:r∈Ioo 0 η)(s:ℝ)(m:↥W):J r s m∈H.outside:=
   ((past r rr (i m) (member m)).1 (s+(-w m.val))).2.1
 have order(r:ℝ)(rr:r∈Ioo 0 η)(s t:ℝ)(st:s<t)(m:↥W):Chronological H.g H.timeDirection (J r s m) (J r t m):=
   (past r rr (i m) (member m)).2 _ _ (by linarith)
 have recut:=each_observed_mark_of_an_open_reached_piece_has_a_locally_injective_genuine_positive_material_graph_of_the_same_section_exhausting_its_own_selected_label_at_arbitrarily_small_radius R dyn.mark (fun m:↥W=>m.val.val) i embedding.continuous (fun m=>(origins m).1) (fun m=>(origins m).2) B h hp (fun m=>legs _ (member m)) (fun m:↥W=> -w m.val) (wc.comp continuous_subtype_val).neg η ηp out order axes
 have patches:∀y:↥c.val,OriginalSelectedBalancedSectionGraphAt H R.sectionSet F G y y.val.val:=by
   intro y
   rcases allAngles (mem_univ y) with plus|minus|reached
   · exact the_old_ordinary_arm_graph_already_exhausts_the_true_chosen_separated_label_at_that_same_whole_surface_angle H R.sectionSet F G y y.val.val (arms true y plus)
   · exact the_old_ordinary_arm_graph_already_exhausts_the_true_chosen_separated_label_at_that_same_whole_surface_angle H R.sectionSet F G y y.val.val (arms false y minus)
   · let m:↥W:=⟨y,reached⟩
     obtain ⟨v,vp,Z,zo,ym,t,tc,sc,cuts,lim,inje,sel⟩:=recut m
     apply a_reached_selected_local_graph_with_its_true_material_orbit_formula_at_all_log_heights_is_exhaustive_in_the_actual_full_angle_not_only_the_open_reached_coordinate H R.sectionSet F G W wo y.val.val m (Real.log a/T) v vp.1 Z zo ym t J tc lim (fun z hz=>(cuts z hz).1) _ sel
     simpa only [J,sub_eq_add_neg] using orbits m
 refine ⟨patches,?_⟩
 have onArm(u:Bool)(j:↥c.val)(aj:j∈A u):(∀ᶠ z:ℝ×↥c.val in 𝓝 (0,j),0<z.1→∀s t:ℝ,
   H.flow.eval s (G ((z.1,z.1),F.eval (-s) z.2))∈closure ((Subtype.val:H.outside→M) '' R.sectionSet)→
   H.flow.eval t (G ((z.1,z.1),F.eval (-t) z.2))∈closure ((Subtype.val:H.outside→M) '' R.sectionSet)→s=t) ∧ OriginalPositiveQuadrantRoomGerm f j:=by
   obtain ⟨_,_,vo,_,vc,inv,arm,_,roots⟩:=pack u
   have jV:j.val∈V u:=(sides u).2.2.1 (subset_closure aj)
   let ij:V u:=⟨j.val,jV⟩
   have center:ij∈Ur u ij:=by
     obtain ⟨ch,man,_,_,_,_,_,_,_,_,_,_,vp,_⟩:=arm
     letI :ChartedSpace Ω (V u):=ch
     letI :IsManifold 𝓘(ℝ,Ω) ∞ (V u):=man
     obtain ⟨d',l,v,_,_,_,_,_,_,m,_,ctr,_⟩:=vp
     rw [←m];exact (ctr ij).2
   let idx:OriginalMixedNormalPatchIndex V:=some ⟨u,ij⟩
   have present:j∈originalMixedNormalPatchRoom (Subtype.val:↥c.val→_) A W V Ur idx:=by
     refine ⟨aj,?_⟩
     change originalMaterialOpenLift Subtype.val (V u) ij j∈Ur u ij
     rw [originalMaterialOpenLift_val Subtype.val (V u) ij j jV];exact center
   let incl:↥(V u)→↥c.val:=fun z=>⟨z.val,vc z.property⟩
   have ic:Continuous incl:=continuous_subtype_val.subtype_mk _
   let fwd:=fun z:Ω×↥(V u)=>(z.1,incl z.2)
   have fC:Continuous fwd:=continuous_fst.prodMk (ic.comp continuous_snd)
   have atj:fwd (0,ij)=(0,j):=rfl
   have ft:Tendsto fwd (𝓝 (0,ij)) (𝓝 (0,j)):=atj ▸ fC.continuousAt.tendsto
   have ar:∀ᶠ z:Ω×(V u) in 𝓝 (0,ij),0<z.1.1→0<z.1.2→f (z.1,incl z.2)=write u ij z:=by
     filter_upwards [ft.eventually (views idx j present)] with z eq
     intro ap bp
     have hh:=eq ap bp
     change f (z.1,incl z.2)=write u ij (z.1,originalMaterialOpenLift Subtype.val (V u) ij (incl z.2)) at hh
     rw [originalMaterialOpenLift_val Subtype.val (V u) ij (incl z.2) z.2.property] at hh
     exact hh
   exact ⟨each_original_ordinary_arm_of_the_same_balanced_partial_component_has_a_unique_material_log_time_on_the_closed_actual_acausal_section_without_a_bound_on_its_cut_height R c P k U b u (V u) vc vo inv T a tp kp (Ur u) (write u) roots F fixed f w wc d dp ij ar each,the_actual_registered_arm_inverse_on_its_genuine_open_quadrant_survives_in_the_same_whole_angular_material_reference R c P k U b u (V u) vc vo inv T a (Ur u) (write u) roots f ij ar⟩
 have mC:Continuous (fun y:↥c.val=>y.val.val.point):=OriginalExteriorSideGerm.point_continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
 have FC:Continuous (fun z:ℝ×↥c.val=>F.eval z.1 z.2):=by
   have eq:(fun z:ℝ×↥c.val=>(F.eval z.1 z.2).val)=(fun z:ℝ×↥c.val=>P z.1 z.2.val):=funext (fun z=>fr z.1 z.2)
   apply continuous_induced_rng.mpr
   change Continuous (fun z:ℝ×↥c.val=>(F.eval z.1 z.2).val)
   rw [eq]
   exact dyn.motion.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
 letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
 obtain ⟨l,cl⟩:=c.property
 have cK:IsCompact c.val:=cl ▸ ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1
 letI :CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp cK
 have uniq(y:↥c.val):∀ᶠ z:ℝ×↥c.val in 𝓝 (0,y),0<z.1→∀s t:ℝ,
   H.flow.eval s (G ((z.1,z.1),F.eval (-s) z.2))∈closure ((Subtype.val:H.outside→M) '' R.sectionSet)→
   H.flow.eval t (G ((z.1,z.1),F.eval (-t) z.2))∈closure ((Subtype.val:H.outside→M) '' R.sectionSet)→s=t:=by
   rcases allAngles (mem_univ y) with h₁|h₂|hy
   · exact (onArm true y h₁).1
   · exact (onArm false y h₂).1
   · let m:↥W:=⟨y,hy⟩
     let Q:=originalMaterialOpenLift (C:=↥c.val) id W m
     have qc:Tendsto Q (𝓝 y) (𝓝 m):=originalMaterialOpenLift_tendsto id continuous_id W wo m y hy
     have qt:Tendsto (fun z:ℝ×↥c.val=>(z.1,Q z.2)) (𝓝 ((0:ℝ),y)) (𝓝 ((0:ℝ),m)):=continuous_fst.continuousAt.tendsto.prodMk_nhds (qc.comp continuous_snd.continuousAt.tendsto)
     have yy:∀ᶠ z:ℝ×↥c.val in 𝓝 ((0:ℝ),y),z.2∈W:=(continuous_snd.tendsto _).eventually (wo.mem_nhds hy)
     have rr:∀ᶠ z:ℝ×↥c.val in 𝓝 ((0:ℝ),y),z.1<η:=(continuous_fst.tendsto _).eventually (Iio_mem_nhds ηp)
     have free:=(H.the_ambient_closure_and_every_separated_closure_of_the_same_original_DOC_acausal_cut_have_no_chronologically_related_endpoints_in_either_direction_including_coincident_events R.sectionSet R.acausal).1
     filter_upwards [qt.eventually (orbits m),yy,rr] with z arm wz rη
     intro rpos
     have back:(Q z.2).val=z.2:=by rw [show Q z.2=(⟨z.2,wz⟩:↥W) from originalMaterialOpenLift_val id W m z.2 wz]
     let κ':=Real.log a/T
     have eq(s:ℝ):J z.1 (κ'*s) (Q z.2)=H.flow.eval s (G ((z.1,z.1),F.eval (-s) z.2)):=by
       have v:=arm rpos (κ'*s)
       have div:(κ'*s)/κ'=s:=by field_simp [show κ'≠0 from kp.ne']
       change J z.1 (κ'*s) (Q z.2)=H.flow.eval ((κ'*s)/κ') (G ((z.1,z.1),F.eval (-((κ'*s)/κ')) (Q z.2).val)) at v
       rwa [div,back] at v
     intro s t hs ht
     rw [←eq s] at hs
     rw [←eq t] at ht
     rcases lt_trichotomy s t with hst|hst|hst
     · exact False.elim (free _ hs _ ht (order z.1 ⟨rpos,rη⟩ _ _ (mul_lt_mul_of_pos_left hst kp) (Q z.2)))
     · exact hst
     · exact False.elim (free _ ht _ hs (order z.1 ⟨rpos,rη⟩ _ _ (mul_lt_mul_of_pos_left hst kp) (Q z.2)))
 obtain ⟨γ,γp,γd,hh,gg,hc,ggc,rim,values,cov⟩:=all_the_selected_original_section_patches_glue_to_one_uniform_material_recut_and_exhaust_each_actual_separated_edge_label_in_that_same_graph H R.sectionSet F G (fun y=>y.val.val) mC d dp FC (fun r rr y=>(inc (r,r) ⟨rr,rr⟩ y).2) patches uniq

 have middle:=the_actual_observed_middle_open_angular_inclusion_preserves_the_positive_room_germs_of_the_very_same_original_mixed_material_writer R c U b B h W wo wm embedding f (fun y hy=>views none y hy) (by
   obtain ⟨v,vp,reg⟩:=square
   exact ⟨v,vp,fun m a b hA hB=>reg (i m) (member m) a b hA hB⟩)
 have nat(y:↥c.val):OriginalPositiveQuadrantRoomGerm f y:=by
   rcases allAngles (mem_univ y) with h₁|h₂|h₃
   · exact (onArm true y h₁).2
   · exact (onArm false y h₂).2
   · exact middle y h₃
 obtain ⟨δ,δp,regular⟩:=compact_true_positive_quadrant_inverse_germs_supply_one_uniform_positive_diagonal_of_the_original_balanced_material_reference f w wc nat
 let d₀:=min δ d
 let a₀:=min γ d₀
 have d₀p:0<d₀:=lt_min δp dp
 have a₀p:0<a₀:=lt_min γp d₀p
 have d₀d:d₀≤d:=min_le_right _ _
 have d₀δ:d₀≤δ:=min_le_left _ _
 have a₀d:a₀≤d₀:=min_le_right _ _
 have a₀γ:a₀≤γ:=min_le_left _ _
 have outside(r:ℝ)(rr:r∈Ioo (0:ℝ) d₀)(y:↥c.val):G ((r,r),y)∈H.outside:=by
   have hrd:r∈Ioo (0:ℝ) d:=⟨rr.1,rr.2.trans_le d₀d⟩
   exact (inc (r,r) ⟨hrd,hrd⟩ y).1
 have smaller(n:Ω)(hn:n∈truePositiveNormalSquare d₀):n∈truePositiveNormalSquare d:=
   ⟨⟨hn.1.1,hn.1.2.trans_le d₀d⟩,⟨hn.2.1,hn.2.2.trans_le d₀d⟩⟩
 let j:=fun z:↥(Ioo (0:ℝ) d₀)×↥c.val=>(⟨G ((z.1.val,z.1.val),z.2),outside _ z.1.property z.2⟩:H.actualOutsideOpen)
 have nb:IsLocalHomeomorph (fun z=>H.actualOrbitProjection (j z)):=(
    the_balanced_original_positive_material_writers_already_pay_the_native_local_inverse_of_their_actual_zero_time_quotient_reference H F FC G (Real.log a/T) d₀ kp d₀p outside
      (fun s n hn hv y=>fly s n (smaller _ hn) (smaller _ hv) y)
      (fun r rr y=>regular r ⟨rr.1,rr.2.trans_le d₀δ⟩ y)).1
 have times(r:ℝ)(rr:r∈Ioo 0 a₀):Continuous (fun y:↥c.val=>hh (r,y)):=
   hc.comp_continuous (continuous_const.prodMk continuous_id) (fun _=>⟨⟨rr.1,rr.2.trans_le a₀γ⟩,mem_univ _⟩)
 have closed:ContinuousOn gg (Ico 0 a₀×ˢuniv):=ggc.mono (fun _ zz=>⟨⟨zz.1.1,zz.1.2.trans_le a₀γ⟩,zz.2⟩)
 have cov'(y:↥c.val)(v:ℝ)(vp:0<v):∀ᶠ l:ActualS1OriginalLabel H in 𝓝 y.val.val,∀p:H.outside,l.point=p.val→p∈R.sectionSet→∃r∈Ioo 0 a₀,r<v ∧ ∃z:↥c.val,gg (r,z)=p.val:=by
   filter_upwards [cov y univ univ_mem (min v a₀) (lt_min vp a₀p)] with l hit
   intro p hp ps
   obtain ⟨r,rr,z,_,eq⟩:=hit p hp ps
   have rv:r<v ∧ r<a₀:=lt_min_iff.mp (lt_min_iff.mp rr.2).2
   exact ⟨r,⟨rr.1,rv.2⟩,rv.1,z,eq⟩
 obtain ⟨D',ad,us,pf,ph,rb,rg⟩:=the_actual_material_reference_and_the_same_closed_recut_produce_one_original_counting_packet_with_the_exact_original_radius_height_source_and_stationary_projection R c d₀ a₀ a₀p a₀d F FC hh times j nb gg closed rim (fun r ra y=>by
   have v:=values (r.val,y) ⟨⟨r.property.1,ra.trans_le a₀γ⟩,mem_univ _⟩
   exact ⟨v.2.1,v.1⟩) cov'
 refine ⟨γ,γp,γd,hh,gg,hc,ggc,rim,values,cov,D',pf,ph,us.trans_le a₀γ,ad.trans_le d₀d,?_,?_⟩
 · intro z
   let s:↥(Ioo (0:ℝ) d₀):=⟨z.1.val,⟨z.1.property.1,z.1.property.2.trans_eq ad⟩⟩
   exact ⟨j (s,z.2),rfl,rb z.1 s rfl z.2⟩
 · intro z zr
   exact rg z (zr.trans_eq us)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_R20_section_simultaneously_chooses_the_counted_positive_reference_its_full_source_height_and_the_smooth_physical_angular_gauge_of_its_very_same_normal_writer
