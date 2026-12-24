import C30RSeatEndsEveryPartlyMissingOriginalFiniteComponentOfTheActualDegreeSectionOwnsOneUniformFourDimensionalNormalTubeWhoseEveryPositivePointIsInTheOriginalExteriorR2
import C30RSeatEndsTheEntireUniformNormalTubeOfTheOriginalPartlyMissingComponentCarriesTheActualStationaryClockOnAllOfItsAngularLabelsAndPreservesItsZeroTimeMaterialReferenceR2
import C30RSeatEndsTheOneActualDiagonalOfTheUnifiedPositiveNormalTubeProducesItsOwnZeroTimeMaterialReferenceOnTheSameOrbitSpaceAndReadsEveryPhysicalStationaryTranslate
import C30RSeatEndsOnTheSameWholeClockedPartlyMissingPhysicalComponentEveryOrdinaryFiniteAxisMarkHasItsGenuineSmoothUniqueSectionRootAndExhaustsAllNearbyEventsOfTheOriginalProperDegreeOneSectionR2
import C30RSeatEndsTheUniformPhysicalTubeOfThePartlyMissingComponentKeepsItsOwnSmoothObserverReadingsOnTheMeasuredMiddleWithoutChoosingAnotherNormalGauge
import C30RSeatEndsTheWholeActualPartlyMissingTubeHasOneJointlyContinuousMeasuredStationaryClockWhichAgreesOnEachOpenOriginalArmAndEveryTrueReceivingMiddleFootR3
import C30RSeatEndsTheMeasuredStationaryGainOfTheSameEntirePartlyMissingTubeHasOneTrueContinuousAngularNormalizationWithExactlyThePhysicalExponentialRateForEveryTimeR2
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

def ActualBalancedPhysicalTubeWithTheSameDiagonalAndOriginalFiniteRoots {H:ClassificationInput (M:=M) (S:=S)} [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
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
          ActualOneNamedMaterialArmWithItsTwoSidedSourceAndExhaustiveSmoothOldSectionRoots R P k U b s (V s) inv T a B h (w ⁻¹' (closure (A s)∩closure W)) (Uread s) (write s)) ∧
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
            ∃w:↥c.val→ℝ,Continuous w ∧ ∀s y,g s y*Real.exp (w (F₀.eval s y)-w y)=Real.exp ((Real.log a/T)*s)
def ActualPartlyMissingComponentWithTheMeasuredExponentialGaugeInTheOriginalFiniteRecuts {H:ClassificationInput (M:=M) (S:=S)} [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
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
          ActualBalancedPhysicalTubeWithTheSameDiagonalAndOriginalFiniteRoots R c P k U b B h K V T a A W F

theorem the_actual_proper_degree_one_section_owns_a_jointly_continuous_normal_clock_and_its_single_exponential_angular_normalization_on_the_same_geometric_tube_as_all_its_true_finite_axis_roots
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
              ActualPartlyMissingComponentWithTheMeasuredExponentialGaugeInTheOriginalFiniteRecuts R c P k U b B K V T a :=by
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
  obtain ⟨Ur,write,data,r,F₀,K',ε,f,ep,ks,localCover,physical,allReads,g,gp,g0,gT,gc,clock,ct⟩:=
    on_the_same_uniform_tube_its_genuine_signed_arms_and_measured_middle_give_one_jointly_continuous_original_stationary_gain_on_the_entire_marked_component R c P k U b B h K V T a A W F fr fixed (kr ▸ kp)
      (by rwa [←kr]) (fun i=>subset_closure.trans (sides i).2.2.1) (fun i=>(sides i).2.2.2.2) (subset_closure.trans wu) wi WW act hp sys price FC dyn.continuousOrigin (fun i=>(sides i).1) wo (sep.mono subset_closure subset_closure) L lread li legs square allGerms
  refine ⟨Ur,write,?_,r,F₀,K',ε,f,ep,ks,localCover,physical,allReads,g,gp,g0,gT,gc,clock,?_,ct,?_⟩
  · intro up
    obtain ⟨kc,kv,vo,ord,vC,inv,register⟩:=data up
    refine ⟨kc,kv,vo,ord,vC,inv,register,?_⟩
    exact the_positive_original_arm_of_a_partially_missing_component_exhausts_the_entire_section_germ_at_each_actual_finite_mark_by_the_unique_smooth_root_in_the_very_same_signed_gaussian_inverse R P k U b up (V up) inv T a tp (kr ▸ kp) ord B h _ (Ur up) (write up) register
  · exact the_unchanged_zero_time_diagonal_of_the_original_four_dimensional_tube_and_its_true_clock_give_a_single_material_orbit_reference_on_every_actual_positive_radius_and_every_label H F.eval f g ε (fun n a b c d=>(physical n a b c d).1) clock
  · refine ⟨fun y=>(∫t in (0:ℝ)..T,Real.log (g t y))/T,?_⟩
    exact one_true_continuous_positive_stationary_gain_with_its_own_normal_period_price_has_an_exact_exponential_angular_normalization_on_the_same_original_component F.eval g ct gp gc T a tp gT
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_proper_degree_one_section_owns_a_jointly_continuous_normal_clock_and_its_single_exponential_angular_normalization_on_the_same_geometric_tube_as_all_its_true_finite_axis_roots
