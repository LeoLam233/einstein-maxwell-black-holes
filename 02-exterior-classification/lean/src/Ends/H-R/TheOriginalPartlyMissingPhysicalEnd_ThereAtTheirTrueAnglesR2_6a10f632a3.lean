import C30RSeatEndsEveryOriginalFiniteOrdinaryArmInThePartlyMissingComponentCarriesAnExhaustiveCutOfTheActualDegreeOneSectionInTheSameMaterialLogarithmicLayerAtItsActualOriginalAngleR3
import C30RSeatEndsTheOriginalDegreeSectionItselfHasOneBalancedReferenceOnItsEntirePartlyMissingComponentAndEveryPositiveEventInItsRealNormalTubeIsAnActualTranslateWithItsUnboundedLogarithmicTime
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

def ActualFullTimeBalancedTubeWithTheSameTwoPhysicalOldSectionArms {H:ClassificationInput (M:=M) (S:=S)} [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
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
              let κ:=Real.log a/T;let price:=fun y:↥c.val=>Real.exp (-w y)
              let G:=fun z:Ω×↥c.val=>f (trueNormalFibreMove (price z.2) z.1,z.2)
              ∃d>0,(∀n∈truePositiveNormalSquare d,∀y,G (n,y)∈H.outside ∧ ContinuousAt G (n,y)) ∧
                (∀s:ℝ,∀n∈truePositiveNormalSquare d,clockedOriginalNormalMove κ s n∈truePositiveNormalSquare d→∀y,
                   H.flow.eval s (G (n,y))=G (clockedOriginalNormalMove κ s n,F₀.eval s y)) ∧
                (∀n∈truePositiveNormalSquare d,∀y:↥c.val,let r:=Real.sqrt (n.1*n.2);let t:=Real.log (n.1/r)/κ
                  0<r ∧ r<d ∧ G (n,y)=H.flow.eval t (G ((r,r),F₀.eval (-t) y))) ∧
                ∀s j,j∈A s→OriginalPositiveOldSectionGraphAt H R.sectionSet F₀ G j j.val.val.point
def ActualPartlyMissingWholePhysicalTubeWithBothItsExhaustiveOldArmGraphs {H:ClassificationInput (M:=M) (S:=S)} [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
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
          ActualFullTimeBalancedTubeWithTheSameTwoPhysicalOldSectionArms R c P k U b B h K V T a A W F

theorem the_original_proper_degree_section_owns_on_both_named_ordinary_arms_of_its_partly_missing_component_all_of_its_actual_positive_section_points_at_the_original_angle_in_one_and_the_same_balanced_stationary_reference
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
              ActualPartlyMissingWholePhysicalTubeWithBothItsExhaustiveOldArmGraphs R c P k U b B K V T a :=by
  classical
  obtain ⟨R,allQ,P,k,U,b,uo,de,iu,dyn,origin,act,B,components⟩:=the_actual_proper_degree_section_owns_its_whole_balanced_material_tube_and_every_positive_event_in_the_original_tube_equals_the_true_stationary_translate_of_its_balanced_reference_with_the_unchanged_original_label H core z₀
  refine ⟨R,allQ,P,k,U,b,uo,de,iu,dyn,origin,act,B,?_⟩
  intro c incident omitted
  obtain ⟨T,a,κ,tp,gt,kp,kr,et,whole,atOrigin,K,V,cover,ex,disK,disV,tube⟩:=components c incident omitted
  refine ⟨T,a,κ,tp,gt,kp,kr,et,whole,atOrigin,K,V,cover,ex,disK,disV,?_⟩
  obtain ⟨F,fr,A,W,sides,sep,wo,wc,wu,wi,WW,D,L,do',lc,dl,dread,lread,li,O,obs,h,oo,oco,hp,sys,unit,square,body⟩:=tube
  refine ⟨F,fr,A,W,sides,sep,wo,wc,wu,wi,WW,D,L,do',lc,dl,dread,lread,li,O,obs,h,oo,oco,hp,sys,unit,square,?_⟩
  obtain ⟨Ur,write,data,r,F₀,K',ε,f,ep,ks,localCover,physical,views,g,gp,g0,gT,gc,clock,diag,ct,w,sm,rate,d,dp,inc,fly,each⟩:=body
  refine ⟨Ur,write,data,r,F₀,K',ε,f,ep,ks,localCover,physical,views,g,gp,g0,gT,gc,clock,diag,ct,w,sm,rate,d,dp,inc,fly,each,?_⟩
  intro s j aj
  obtain ⟨kc,kv,vo,ordinary,vc,inv,arm,_,roots⟩:=data s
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
  have fixed(y:↥c.val):F.eval T y=y:=Subtype.ext ((fr T y).trans (whole y.val y.property))
  exact every_original_finite_ordinary_arm_has_its_exhaustive_actual_degree_section_graph_in_the_full_component_angle_and_the_same_whole_tube_balanced_zero_time_reference R c P k U b s (V s) vc vo inv T a (Ur s) (write s) roots F fixed f w sm d dp i ar each
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_proper_degree_section_owns_on_both_named_ordinary_arms_of_its_partly_missing_component_all_of_its_actual_positive_section_points_at_the_original_angle_in_one_and_the_same_balanced_stationary_reference
