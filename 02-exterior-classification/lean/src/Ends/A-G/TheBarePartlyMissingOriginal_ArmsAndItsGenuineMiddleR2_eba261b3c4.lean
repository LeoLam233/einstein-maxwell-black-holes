import C30RSeatEndsTheOriginalDegreeSectionItselfHasOneBalancedReferenceOnItsEntirePartlyMissingComponentAndEveryPositiveEventInItsRealNormalTubeIsAnActualTranslateWithItsUnboundedLogarithmicTime
import C30RSeatEndsTheGenuineJointPhysicalFlightsOfTheWholeOriginalPartlyMissingTubeRetainTheirOwnSmoothArmAndReachedMiddlePricesForTheSameGlobalNormalGain
import C30RSeatEndsTheActualFiniteTimeAverageOnOneOriginalPartlyMissingPhysicalTubeIsSmoothInTheVerySameOpenArmAndOriginalMarkedMiddleWithoutAnAuxiliaryGaugeR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem the_fixed_native_measured_axes_of_that_same_positive_physical_middle_have_a_jointly_smooth_gain_in_the_supplied_screen_structure
    (H:ClassificationInput (M:=M) (S:=S))(B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(L:Set H.originalPhysicalSeparatedDoubleSurface)
    (native:∀m∈L,SameOriginalMaterialObserverLegReading H B h m):
    let X:=H.originalPhysicalSeparatedDoubleSurface;let I:=𝓘(ℝ,Ω);let P:=H.originalDoubleKillingLabel
    ∀ch:ChartedSpace Ω X,letI:ChartedSpace Ω X:=ch
      IsManifold I ∞ X →
      ContMDiff I STModel ∞ (fun m:X=>m.val.point) →
      ContMDiff (RModel.prod I) I ∞ (fun z:ℝ×X=>P z.1 z.2) →
      ∀(z:ℝ×X),z.2∈L→P z.1 z.2∈L→
        ContMDiffAt (RModel.prod I) RModel ∞ (fun w:ℝ×X=>theGenuineMarkedMiddleGain B h w.1 w.2) z:=by
  classical
  intro X I P ch man qs act
  let q:=fun m:X=>m.val.point
  letI :ChartedSpace Ω X:=ch
  letI :IsManifold I ∞ X:=man
  let k:=fun m:X=>(B m).gaugedOutgoing (h m);let n:=fun m:X=>(B m).gaugedIncoming (h m)
  have reg(l:X)(ll:l∈L):
      ContMDiffAt I 𝓘(ℝ,SpaceTimeModel) ∞ (fun m=>chartForward (q l) (q m) (k m)) l ∧
      ContMDiffAt I 𝓘(ℝ,SpaceTimeModel) ∞ (fun m=>chartForward (q l) (q m) (n m)) l:=by
    let A:=B l;let p:=q l;let e:=extChartAt STModel p;let Y:=OriginalCornerTransversePlane A.room.axis
    let Q:=A.room.actualAngularLipImmersion;let η:=A.room.actualDoubleAngle∘q
    let col:=fun (i:Bool)(y:Y)=>fderiv ℝ (e∘(A.foot i).flow) (y,0) ((0,1):Y×ℝ)
    obtain ⟨a,b,da,db,_,_,θ0,_,rows⟩:=native l ll
    have η0:η l=0:=θ0
    obtain ⟨_,_,_,ds⟩:=A.room.the_true_common_lip_and_its_native_physical_angular_projection_are_smooth_reciprocal_readers_of_exactly_the_selected_double_stratum A.side A.sideRead
    have derivative:ContMDiffAt I 𝓘(ℝ,Y) ∞ η l:=ds.self_of_nhds.1.comp l (qs l)
    have first:=A.both_of_the_original_registered_foot_flows_and_the_common_lip_give_an_invertible_smooth_four_column_normal_frame_on_a_true_angular_neighbourhood
    have d₁:ContDiffAt ℝ ∞ (fun z:Y=>a z • col true z) (η l):=by rw [η0];exact da.smul (first.self_of_nhds.2.2.1 true).1
    have d₂:ContDiffAt ℝ ∞ (fun z:Y=>b z • col false z) (η l):=by rw [η0];exact db.smul (first.self_of_nhds.2.2.1 false).1
    have member:∀ᶠ m:X in 𝓝 l,q m∈e.source:=(qs l).continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))
    have axes:∀ᶠ m:X in 𝓝 l,chartForward p (q m) (k m)=a (η m) • col true (η m) ∧ chartForward p (q m) (n m)=b (η m) • col false (η m):=by
      filter_upwards [rows,member] with m row inc
      have h₁:=row 1 0
      have h₂:=row 0 1
      have ev:q m=Q (η m):=congrArg Prod.fst h₁
      have v:=congrArg Prod.snd h₁; have w:=congrArg Prod.snd h₂
      change (1:ℝ) • k m + (0:ℝ) • n m=chartBackward p (Q (η m)) ((1:ℝ) • (a (η m) • col true (η m))+(0:ℝ) • (b (η m) • col false (η m))) at v
      change (0:ℝ) • k m + (1:ℝ) • n m=chartBackward p (Q (η m)) ((0:ℝ) • (a (η m) • col true (η m))+(1:ℝ) • (b (η m) • col false (η m))) at w
      simp only [zero_smul,one_smul,add_zero,zero_add] at v w
      have eqBack (j:SpaceTimeModel): (chartBackward p (Q (η m)) j : SpaceTimeModel)=chartBackward p (q m) j :=
        congrArg (fun x:M=>(chartBackward p x j : SpaceTimeModel)) ev.symm
      have undo (j:SpaceTimeModel) : chartForward p (q m) (chartBackward p (Q (η m)) j)=j :=
        (congrArg (chartForward p (q m)) (eqBack j)).trans (chartForward_backward p (q m) inc j)
      exact ⟨(congrArg (chartForward p (q m)) v).trans (undo _),(congrArg (chartForward p (q m)) w).trans (undo _)⟩
    have d₁':ContMDiffAt 𝓘(ℝ,Y) 𝓘(ℝ,SpaceTimeModel) ∞ (fun z:Y=>a z • col true z) (η l):=contMDiffAt_iff_contDiffAt.mpr d₁
    have d₂':ContMDiffAt 𝓘(ℝ,Y) 𝓘(ℝ,SpaceTimeModel) ∞ (fun z:Y=>b z • col false z) (η l):=contMDiffAt_iff_contDiffAt.mpr d₂
    exact ⟨(d₁'.comp l derivative).congr_of_eventuallyEq (axes.mono (fun _ a=>a.1)),(d₂'.comp l derivative).congr_of_eventuallyEq (axes.mono (fun _ a=>a.2))⟩
  exact the_actual_measured_stationary_normal_gain_is_jointly_smooth_where_its_source_and_recipient_lie_in_the_one_physical_observer_footprint H q P k n L qs act (fun _ _=>rfl) reg
end
end EMClassification.C30RSeatEnds

open Set Filter Function Topology TopologicalSpace Metric
open MeasureTheory
open scoped Interval
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
local notation "Ω" => (ℝ×ℝ)
set_option maxHeartbeats 1600000

def ActualAllTimeBalancedPhysicalTubeWithItsSmoothMarkedGaugeAndRealProductRoots {H:ClassificationInput (M:=M) (S:=S)} [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
    (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
    (K V:Bool→Set (edgeOf R.sectionSet))(T a:ℝ)(A:Bool→Set ↥c.val)(W:Set ↥c.val)(F₀:StationaryFlow ↥c.val):Prop:=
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
              ∃d>0,(∀n∈truePositiveNormalSquare d,∀y,G (n,y)∈H.outside ∧ ContinuousAt G (n,y)) ∧
                (∀s:ℝ,∀n∈truePositiveNormalSquare d,clockedOriginalNormalMove κ s n∈truePositiveNormalSquare d→∀y,
                   H.flow.eval s (G (n,y))=G (clockedOriginalNormalMove κ s n,F₀.eval s y)) ∧
                ∀n∈truePositiveNormalSquare d,∀y:↥c.val,let r:=Real.sqrt (n.1*n.2);let t:=Real.log (n.1/r)/κ
                  0<r ∧ r<d ∧ G (n,y)=H.flow.eval t (G ((r,r),F₀.eval (-t) y))
def ActualPartlyMissingWholeMaterialTubeWithAngularlySmoothReferenceReadings {H:ClassificationInput (M:=M) (S:=S)} [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
    (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
    (K V:Bool→Set (edgeOf R.sectionSet))(T a:ℝ):Prop:=
    let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point
    ∃F:StationaryFlow ↥c.val,(∀s y,(F.eval s y).val=P s y.val) ∧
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
          ActualAllTimeBalancedPhysicalTubeWithItsSmoothMarkedGaugeAndRealProductRoots R c P k U b B h K V T a A W F

theorem the_actual_degree_section_owns_the_same_full_time_partly_missing_material_reference_with_a_smooth_true_angular_normalization_on_both_named_arms_and_the_reached_middle
    [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel):
    ∃R:OriginalC30RSignedDegreeSection H,
      (∀q:OrbitSpace H.flow H.outside,∃z:R.sectionSet,H.actualOrbitProjection z.val=q) ∧
      let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface
      ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
        IsOpen U ∧ doubleEdgeOf R⊆U ∧ (∀s y,P s y∈U↔y∈U) ∧ NativeMixedLabelDynamics R P k U b ∧
        (∀y:U,∀n:X,H.OriginalSignedCutRayOrigin (k y.val).1 (k y.val).2 n.val↔n=b y) ∧
        (∀y:U,∀s,∀z:U,z.val=P s y.val→b z=H.originalDoubleKillingLabel s (b y)) ∧
        ∃B:(m:X)→H.ActualDoubleAxisMark m.val,∀c:edgeComponents R.sectionSet,
         (c.val∩U).Nonempty→(c.val\U).Nonempty→
          ∃T a κ:ℝ,0<T ∧ 1<a ∧ 0<κ ∧ κ=Real.log a/T ∧ Real.exp (κ*T)=a ∧
            (∀y∈c.val,P T y=y) ∧
            (∀y:U,y.val∈c.val→let m:=b y;let p:=m.val.point
              H.originalDoubleKillingLabel T m=m ∧ ∀u:ℝ,0<u→
                H.framePush T p ((B m).gaugedOutgoing u)=a • (B m).gaugedOutgoing u ∧
                H.framePush T p ((B m).gaugedIncoming u)=a⁻¹ • (B m).gaugedIncoming u ∧
                2*H.g p (H.framePush T p ((B m).gaugedOutgoing u)) ((B m).gaugedIncoming u)=a) ∧
            ∃K V:Bool→Set E,c.val⊆U∪(V true∪V false) ∧ c.val\U=K true∪K false ∧ Disjoint (K true) (K false) ∧ Disjoint (V true) (V false) ∧
              ActualPartlyMissingWholeMaterialTubeWithAngularlySmoothReferenceReadings R c P k U b B K V T a :=by
  classical
  obtain ⟨R,allQ,P,k,U,b,uo,de,iu,dyn,origin,act,B,components⟩:=
    the_original_partly_missing_component_assembles_one_uniform_physical_normal_tube_with_the_actual_smooth_leg_readings_at_all_marked_points_of_its_own_compact_middle H core z₀
  refine ⟨R,allQ,P,k,U,b,uo,de,iu,dyn,origin,act,B,?_⟩
  intro c incident omitted
  obtain ⟨T,a,κ,tp,gt,kp,kr,period,whole,atOrigin,K,V,cover,ex,disK,disV,tube⟩:=components c incident omitted
  refine ⟨T,a,κ,tp,gt,kp,kr,period,whole,atOrigin,K,V,cover,ex,disK,disV,?_⟩
  obtain ⟨F,fr,A,W,sides,sep,wo,wc,wu,wi,WW,D,L,do',lc,dl,dread,lread,li,O,obs,h,oo,oco,hp,sys,unit,square,legs,body⟩:=tube
  refine ⟨F,fr,A,W,sides,sep,wo,wc,wu,wi,WW,D,L,do',lc,dl,dread,lread,li,O,obs,h,oo,oco,hp,sys,unit,square,?_⟩
  have allGerms:=the_already_constructed_original_normal_tube_on_the_whole_partly_missing_component_has_the_actual_physical_germ_of_each_and_every_original_open_reader_including_its_entire_material_middle R c P k U uo b dyn.continuousOrigin B h K V T a A W (fun i=>(sides i).1) (fun i=>(sides i).2.2.1) sep wo wu body
  have fixed(y:↥c.val):F.eval T y=y:=Subtype.ext ((fr T y).trans (whole y.val y.property))
  have price(y:U)(hc:y.val∈c.val):theGenuineMarkedMiddleGain B h T (b y)=a:=by
    obtain ⟨id,normal⟩:=atOrigin y hc
    let u:SpaceTimeModel:=H.framePush T (b y).val.point ((B (b y)).gaugedOutgoing (h (b y)))
    let φ:=fun v:H.originalPhysicalSeparatedDoubleSurface=>2*H.g v.val.point u ((B v).gaugedIncoming (h v))
    exact (congrArg φ id).trans (normal (h (b y)) (hp _)).2.2
  have FC:Continuous (fun z:ℝ×↥c.val=>F.eval z.1 z.2):=by
    have eq:(fun z:ℝ×↥c.val=>(F.eval z.1 z.2).val)=(fun z:ℝ×↥c.val=>P z.1 z.2.val):=funext (fun z=>fr z.1 z.2)
    apply continuous_induced_rng.mpr
    change Continuous (fun z:ℝ×↥c.val=>(F.eval z.1 z.2).val)
    rw [eq]
    exact dyn.motion.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨Ur,write,data,r,F₀,K',ε,f,ep,ks,localCover,physical,allReads,g,gp,g0,gT,gc,clock,ct,midData,armData,motion⟩:=
    one_and_the_same_whole_partly_missing_physical_tube_owns_both_joint_angular_flights_and_all_three_actual_smooth_angular_gain_readings R c P k U b B h K V T a A W F fr fixed (kr ▸ kp)
      (by rwa [←kr]) (fun i=>subset_closure.trans (sides i).2.2.1) (fun i=>(sides i).2.2.2.2) (subset_closure.trans wu) wi WW act hp sys price FC dyn.continuousOrigin (fun i=>(sides i).1) wo (sep.mono subset_closure subset_closure) L lread li legs square allGerms
  refine ⟨Ur,write,?_,r,F₀,K',ε,f,ep,ks,localCover,physical,allReads,g,gp,g0,gT,gc,clock,?_,ct,?_⟩
  · intro up
    obtain ⟨kc,kv,vo,ord,vC,inv,register⟩:=data up
    refine ⟨kc,kv,vo,ord,vC,inv,register,?_,?_⟩
    · exact the_positive_original_arm_of_a_partially_missing_component_exhausts_the_entire_section_germ_at_each_actual_finite_mark_by_the_unique_smooth_root_in_the_very_same_signed_gaussian_inverse R P k U b up (V up) inv T a tp (kr ▸ kp) ord B h _ (Ur up) (write up) register
    · exact each_actual_registered_ordinary_patch_of_the_partly_missing_original_component_exhausts_the_same_sections_finite_edge_by_its_own_positive_normal_product_and_registered_angular_label_with_the_literal_integer_stationary_flight R P k U b up (V up) inv T a tp (kr ▸ kp) ord B h _ (Ur up) (write up) register
  · exact the_unchanged_zero_time_diagonal_of_the_original_four_dimensional_tube_and_its_true_clock_give_a_single_material_orbit_reference_on_every_actual_positive_radius_and_every_label H F.eval f g ε (fun n a b c d=>(physical n a b c d).1) clock
  · let w:=fun y:↥c.val=>(∫t in (0:ℝ)..T,Real.log (g t y))/T
    obtain ⟨wc,rate⟩:=one_true_continuous_positive_stationary_gain_with_its_own_normal_period_price_has_an_exact_exponential_angular_normalization_on_the_same_original_component F.eval g ct gp gc T a tp gT
    refine ⟨w,wc,rate,?_,?_,?_⟩
    · intro up
      obtain ⟨av,inv,v,owned,matched⟩:=armData up
      exact ⟨av,the_one_actual_period_normalization_of_the_glued_material_clock_agrees_on_its_whole_open_arm_with_a_smooth_function_of_the_original_immersed_angular_mark R c P (V up) inv F fr (A up) av (sides up).2.2.2.2 T (Real.log a/T) tp g v owned matched⟩
    · let X:=H.originalPhysicalSeparatedDoubleSurface
      let I:=𝓘(ℝ,Ω)
      let q:=fun m:X=>m.val.point
      obtain ⟨ch,man,qs,γ,acts,_,_⟩:=the_original_separated_bifurcation_origins_have_their_own_smooth_two_dimensional_structure_and_the_actual_stationary_flow_acts_smoothly_by_isometries_of_their_true_induced_metric H
      letI :ChartedSpace Ω X:=ch
      letI :IsManifold I ∞ X:=man
      let a₀:=fun z:ℝ×X=>theGenuineMarkedMiddleGain B h z.1 z.2
      let u:=fun m:X=>(∫s in (0:ℝ)..T,Real.log (a₀ (s,m)))/T
      have pure:=the_fixed_native_measured_axes_of_that_same_positive_physical_middle_have_a_jointly_smooth_gain_in_the_supplied_screen_structure H B h L legs ch man qs acts
      have pos(s:ℝ)(m:X)(hm:m∈D):0<a₀ (s,m):=by
        obtain ⟨y,hy,hu,mm⟩:=(dread m).mp hm
        rw [←mm]
        change 0<theGenuineMarkedMiddleGain B h s (b ⟨y.val,hu⟩)
        rw [←midData s y hy hu]
        exact gp s y
      have sm(s:ℝ)(m:X)(hm:m∈D):ContMDiffAt (RModel.prod I) RModel ∞ a₀ (s,m):=by
        have ml:=dl (subset_closure hm)
        exact pure (s,m) ml (li s m ml)
      have ud:=one_true_positive_normal_scale_smooth_on_an_open_angular_room_has_a_smooth_finite_time_mean_on_that_same_room T tp a₀ D do' (fun s _ m hm=>pos s m hm) (fun s _ m hm=>sm s m hm)
      refine ⟨ch,D,u,man,qs,γ,do',ud,?_⟩
      intro y hy
      have hv:=wu (subset_closure hy)
      let m:=b ⟨y.val,hv⟩
      have md:m∈D:=(dread m).mpr ⟨y,hy,hv,rfl⟩
      refine ⟨hv,md,?_⟩
      apply congrArg (fun a:ℝ=>a/T)
      apply intervalIntegral.integral_congr
      intro s _
      exact congrArg Real.log (midData s y hy hv)
    have panels(s:Bool):∀i:V s,i∈Ur s i ∧ ∀ᶠ z:Ω×V s in 𝓝 (0,i),0<z.1.1→0<z.1.2→ContinuousAt (write s i) z:=by
      obtain ⟨_,_,_,_,vc,inv,reg⟩:=data s
      exact the_actual_normal_exponential_reader_chosen_on_each_original_ordinary_arm_is_physically_continuous_at_every_nearby_positive_pair_and_angular_label R P k U b s (V s) inv T a B h _ (Ur s) (write s) reg
    have cont:=the_actual_joint_open_readers_on_the_two_material_arms_and_the_original_positive_middle_make_the_single_glued_normal_tube_physically_continuous_at_every_nearby_positive_event_of_each_label R c U uo b dyn.continuousOrigin B h V A W (fun s=>(data s).2.2.1) (fun i=>subset_closure.trans (sides i).2.2.1) (subset_closure.trans wu) wo WW Ur write panels L (fun y hy=>(lread _).mpr ⟨y,subset_closure hy,wu (subset_closure hy),rfl⟩) square f allReads
    letI :T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
    obtain ⟨l,cl⟩:=c.property
    have cK:IsCompact c.val:=cl ▸ ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 l).2.1
    letI :CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp cK
    let price:=fun y:↥c.val=>Real.exp (-w y)
    let G:=fun z:Ω×↥c.val=>f (trueNormalFibreMove (price z.2) z.1,z.2)
    obtain ⟨δ,dp,inc,_⟩:=the_angular_mean_of_the_same_real_stationary_gain_selects_a_uniform_balanced_tube_with_its_literal_original_material_readings_and_its_exponential_physical_action H F.eval f g (Real.log a/T) w wc ε ep (fun n s t u v=>(physical n s t u v).1) gp rate clock
    have fc(p:M):Continuous (fun t:ℝ=>H.flow.eval t p):=H.flow_smooth.continuous.comp (continuous_id.prodMk continuous_const)
    have pc(y:↥c.val):Continuous (fun t:ℝ=>F.eval t y):=FC.comp (continuous_id.prodMk continuous_const)
    obtain ⟨d,small,smooth,all,balanced⟩:=the_same_measured_angular_normalization_and_the_joint_physical_germs_recover_every_positive_normal_event_as_the_exact_original_translate_of_its_own_balanced_zero_time_point H.flow F f g (Real.log a/T) (kr ▸ kp) w wc rate fc pc cont motion
    let e:=min d δ
    have ed:e≤d:=min_le_left _ _
    have eδ:e≤δ:=min_le_right _ _
    have subset(n:Ω)(hn:n∈truePositiveNormalSquare e):n∈truePositiveNormalSquare d:=⟨⟨hn.1.1,hn.1.2.trans_le ed⟩,⟨hn.2.1,hn.2.2.trans_le ed⟩⟩
    refine ⟨e,lt_min small dp,?_,?_,?_⟩
    · intro n hn y
      exact ⟨inc n hn.1.1 (hn.1.2.trans_le eδ) hn.2.1 (hn.2.2.trans_le eδ) y,smooth n (subset n hn) y⟩
    · intro s n hn hm y
      exact all s n (subset n hn) (subset _ hm) y
    · intro n hn y
      obtain ⟨pos,_,eq⟩:=balanced n (subset n hn) y
      have Epos:0<e:=lt_min small dp
      have inequality:n.1*n.2<e*e:=(mul_lt_mul_of_pos_right hn.1.2 hn.2.1).trans (mul_lt_mul_of_pos_left hn.2.2 Epos)
      have sq:Real.sqrt (n.1*n.2)^2=n.1*n.2:=Real.sq_sqrt (mul_nonneg hn.1.1.le hn.2.1.le)
      exact ⟨pos,by nlinarith [Real.sqrt_nonneg (n.1*n.2)],eq⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_degree_section_owns_the_same_full_time_partly_missing_material_reference_with_a_smooth_true_angular_normalization_on_both_named_arms_and_the_reached_middle
