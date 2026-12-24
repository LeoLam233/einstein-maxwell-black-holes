import C30RSeatEndsTheSameOriginalMeasuredMiddleOfTheClockedPhysicalTubeMovesJointlyInTheNearbyActualAngleAndBothPositiveNormalLegsAtEveryFixedStationaryTimeR4
import C30RSeatEndsOnEitherInvariantArmTheOneGlobalPhysicalTubeCarriesEveryOldStationaryTimeOnExactlyTheOriginalAngularOrbitWithItsTrueExponentialClockR4
import C30RSeatEndsThePhysicalClockOnTheVerySameGluedNormalTubeOverItsAttainedMiddleIsTheMeasuredOriginalBoostOfItsOwnReceivingMarkedFootR2
import C30RSeatEndsTheMarkedLegReadingsOfTheSamePhysicalMiddleAlreadyPayJointSmoothnessOfTheMeasuredNormalGainWithoutAnySeparateAngularGaugeOrStationaryConnectionR2
import C30RSeatEndsTheGenuineAgreementOfNormalMultipliersOnOpenMaterialOverlapsMakesTheSameRealStationaryClockLocallyIdenticalToEveryNativeReaderWithNoDiscontinuousPatchChoice
import C30RSeatEndsAtEveryRealReceivingMarkOfTheGluedMiddleTheFullStationaryFibreGainIsForcedByTheSameSignedMaterialInverseAndThereforeAgreesExactlyOnTheArmOverlap
import C30RSeatEndsEveryNamedOriginalMaterialReaderIsAFullPositiveGermOfTheOneExistingUniformPhysicalTubeOnTheSameEntirePartlyMissingComponent
import C30RSeatEndsOnEitherInvariantArmTheOneGlobalPhysicalTubeCarriesEveryOldStationaryTimeOnExactlyTheOriginalAngularOrbitWithItsTrueExponentialClockR2
import C30RSeatEndsThePhysicalClockOnTheVerySameGluedNormalTubeOverItsAttainedMiddleIsTheMeasuredOriginalBoostOfItsOwnReceivingMarkedFoot
open Set Filter Function Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
def ActualUniformNormalTubeWithItsGenuineJointAngularFlightAndContinuousOriginalGain {H:ClassificationInput (M:=M) (S:=S)}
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
          ActualNamedRegisteredOriginalArmWithAllPhysicalFlights R P k U b s (V s) inv T a B h (w ⁻¹' (closure (A s)∩closure W)) (Uread s) (write s)) ∧
      let ι:↥c.val→edgeOf R.sectionSet:=Subtype.val
      let D:=originalMixedNormalPatchRoom ι A W V Uread
      let J:=originalMixedNormalPatchEvent ι V write (partialMaterialMiddleFlight R c U b B h)
      ∃(reader:↥c.val→OriginalMixedNormalPatchIndex V)(F:Finset ↥c.val)(K':↥c.val→Set ↥c.val)(ε:ℝ)(f:Ω×↥c.val→M),
        0<ε ∧ (∀i,IsCompact (K' i) ∧ K' i⊆D (reader i)) ∧ (∀y:↥c.val,∃i∈F,y∈interior (K' i)) ∧
        (∀n:Ω,0<n.1→n.1<ε→0<n.2→n.2<ε→
          (∀y:↥c.val,f (n,y)∈H.outside) ∧ ∀i∈F,∀y∈K' i,f (n,y)=J (reader i) (n,y)) ∧
        (∀j y,y∈D j→∀ᶠ z:Ω×↥c.val in 𝓝 (0,y),0<z.1.1→0<z.1.2→f z=J j z) ∧
        ∃g:ℝ→↥c.val→ℝ,(∀s y,0<g s y) ∧ (∀y,g 0 y=1) ∧ (∀y,g T y=a) ∧
          (∀s t y,g (s+t) y=g t y*g s (F₀.eval t y)) ∧ (∀s y,sameStationaryNormalFibre H.flow.eval F₀.eval f s y (g s y)) ∧ Continuous (fun z:ℝ×↥c.val=>g z.1 z.2) ∧ ∀s y,samePhysicalJointAngularBoostGerm H.flow.eval F₀.eval f s y (g s)

theorem the_original_stationary_time_on_the_entire_partly_missing_physical_tube_is_joint_in_the_actual_angular_label_and_the_two_positive_normal_legs_and_its_multiplier_is_jointly_continuous
    {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
    (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
    (K V:Bool→Set (edgeOf R.sectionSet))(T a:ℝ)(A:Bool→Set ↥c.val)(W:Set ↥c.val)
    (F:StationaryFlow ↥c.val)(fr:∀s y,(F.eval s y).val=P s y.val)(fixed:∀y,F.eval T y=y)
    (hk:0<Real.log a/T)(period:Real.exp ((Real.log a/T)*T)=a)
    (av:∀s,A s⊆Subtype.val ⁻¹' V s)(ai:∀i s y,F.eval s y∈A i↔y∈A i)
    (wu:W⊆Subtype.val ⁻¹' U)(wi:∀s y,F.eval s y∈W↔y∈W)(Wcov:(univ:Set ↥c.val)⊆A true∪(A false∪W))
    (act:∀y:U,∀s,∀z:U,z.val=P s y.val→b z=H.originalDoubleKillingLabel s (b y))
    (hp:∀m,0<h m)(sys:TrueMeasuredBoostSystem H B)(pMid:∀u:U,u.val∈c.val→theGenuineMarkedMiddleGain B h T (b u)=a)
    (fc:Continuous (fun z:ℝ×↥c.val=>F.eval z.1 z.2))(bc:Continuous b)(ao:∀up,IsOpen (A up))(wo:IsOpen W)(sep:Disjoint (A true) (A false))
    (L:Set H.originalPhysicalSeparatedDoubleSurface)(lread:∀m,m∈L↔∃u:↥c.val,u∈closure W ∧ ∃hv:u.val∈U,b ⟨u.val,hv⟩=m)
    (li:∀s m,m∈L→H.originalDoubleKillingLabel s m∈L)(leg:∀m∈L,SameOriginalMaterialObserverLegReading H B h m)
    (square:let q:=fun m:H.originalPhysicalSeparatedDoubleSurface=>m.val.point
      let phase:=originalCornerNormalPhase q (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m))
      let J:=fun z:ℝ×ℝ×H.originalPhysicalSeparatedDoubleSurface=>H.actualExpBase (phase z.2.2 z.1 z.2.1)
      ∃δ>0,∀m∈L,∀a b:ℝ,|a|<δ→|b|<δ→MaterialRoomAt J (a,b,m))
    (tube:ActualUniformNamedTubeWithAllItsPhysicalReaderGerms R c P k U b B h K V T a A W):
    ActualUniformNormalTubeWithItsGenuineJointAngularFlightAndContinuousOriginalGain R c P k U b B h K V T a A W F:=by
  classical
  let C:=↥c.val;let E:=edgeOf R.sectionSet;let ι:C→E:=Subtype.val
  obtain ⟨D,write,dat,reader,S₀,K',ε,f,ep,sub,cov,pos,views⟩:=tube
  refine ⟨D,write,dat,reader,S₀,K',ε,f,ep,sub,cov,pos,views,?_⟩
  let J:=partialMaterialMiddleFlight R c U b B h
  have atArm(up:Bool)(i:V up)(y:C)(ya:y∈A up)(yi:(⟨y.val,av up ya⟩:V up)∈D up i):
      ∀ᶠ n:Ω in 𝓝 0,0<n.1→0<n.2→f (n,y)=write up i (n,⟨y.val,av up ya⟩):=by
    let I:OriginalMixedNormalPatchIndex V:=some ⟨up,i⟩
    have h:y∈originalMixedNormalPatchRoom ι A W V D I:=by
      refine ⟨ya,?_⟩
      change originalMaterialOpenLift ι (V up) i y∈D up i
      rw [originalMaterialOpenLift_val ι (V up) i y (av up ya)]
      exact yi
    have Q:=views I y h
    have tend:Tendsto (fun n:Ω=>(n,y)) (𝓝 0) (𝓝 (0,y)):=tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [tend.eventually Q] with n q
    intro a b
    have q':=q a b
    change f (n,y)=write up i (n,originalMaterialOpenLift ι (V up) i y) at q'
    rwa [originalMaterialOpenLift_val ι (V up) i y (av up ya)] at q'
  have atMiddle(y:C)(hy:y∈W):∀ᶠ n:Ω in 𝓝 0,0<n.1→0<n.2→f (n,y)=J (n,y):=by
    have Q:=views none y hy
    exact (show Tendsto (fun n:Ω=>(n,y)) (𝓝 0) (𝓝 (0,y)) from tendsto_id.prodMk_nhds tendsto_const_nhds).eventually Q
  have inside(y:C):∀ᶠ n:Ω in 𝓝 0,0<n.1→0<n.2→f (n,y)∈H.outside:=by
    have a':∀ᶠ n:Ω in 𝓝 0,n.1<ε:=continuous_fst.continuousAt.eventually (gt_mem_nhds ep)
    have b':∀ᶠ n:Ω in 𝓝 0,n.2<ε:=continuous_snd.continuousAt.eventually (gt_mem_nhds ep)
    filter_upwards [a',b'] with n a' b' ha hb
    exact (pos n ha a' hb b').1 y
  obtain ⟨gmid,expr,mid⟩:=the_original_observers_measured_gain_is_the_actual_stationary_multiplier_at_each_source_point_of_the_attained_middle_in_the_same_genuine_normal_tube R c P U b act B h hp sys T a pMid F fr W wu wi f inside atMiddle
  let κ:=Real.log a/T
  have cTime(s:ℝ):Continuous (F.eval s):=fc.comp (continuous_const.prodMk continuous_id)
  have fuller(up:Bool)(i:V up)(y:C)(ya:y∈A up)(yi:(⟨y.val,av up ya⟩:V up)∈D up i):
      ∀ᶠ w:Ω×C in 𝓝 (0,y),0<w.1.1→0<w.1.2→f w=write up i (w.1,originalMaterialOpenLift ι (V up) i w.2):=by
    let I:OriginalMixedNormalPatchIndex V:=some ⟨up,i⟩
    have h:y∈originalMixedNormalPatchRoom ι A W V D I:=by
      refine ⟨ya,?_⟩
      change originalMaterialOpenLift ι (V up) i y∈D up i
      rw [originalMaterialOpenLift_val ι (V up) i y (av up ya)]
      exact yi
    exact views I y h
  have one(up:Bool):∃v:C→ℝ,ContinuousOn v (A up) ∧ (∀y,0<v y) ∧ ∀s y,y∈A up→samePhysicalJointAngularBoostGerm H.flow.eval F.eval f s y (fun z=>Real.exp (κ*s)*v z/v (F.eval s z)):=by
    obtain ⟨_,_,Vopen,_,vc,inv,arm⟩:=dat up
    exact on_an_invariant_original_arm_the_full_stationary_motion_of_the_same_physical_normal_tube_is_a_joint_angular_and_positive_normal_germ R c P k U b up (V up) inv T a hk B h _ (D up) (write up) arm F fr (A up) (ao up) Vopen cTime (av up) (ai up) f (fuller up)
  choose v vc vp fullLaw using one
  have vlaw(up:Bool)(s:ℝ)(y:C)(inA:y∈A up):sameStationaryNormalFibre H.flow.eval F.eval f s y (Real.exp (κ*s)*v up y/v up (F.eval s y)):=by
    have pair:Tendsto (fun n:Ω=>(n,y)) (𝓝 0) (𝓝 (0,y)):=tendsto_id.prodMk_nhds tendsto_const_nhds
    exact pair.eventually (fullLaw up s y inA)
  let ga:=fun (up:Bool)(s:ℝ)(y:C)=>Real.exp (κ*s)*v up y/v up (F.eval s y)
  have laws(up:Bool)(y:C)(ys:y∈A up):(∀s,0<ga up s y) ∧ ga up 0 y=1 ∧ ga up T y=a ∧
      (∀s t,ga up (s+t) y=ga up t y*ga up s (F.eval t y)) ∧ ∀s,sameStationaryNormalFibre H.flow.eval F.eval f s y (ga up s y):=by
    refine ⟨fun s=>div_pos (mul_pos (Real.exp_pos _) (vp up y)) (vp up _),?_,?_,?_,fun s=>vlaw up s y ys⟩
    · simp [ga,F.zero,(vp up y).ne']
    · rw [show ga up T y=Real.exp (κ*T)*v up y/v up (F.eval T y) from rfl,fixed y,period];field_simp [(vp up y).ne']
    · intro s t
      dsimp only [ga]
      rw [F.add,mul_add,Real.exp_add]
      field_simp [(vp up (F.eval t y)).ne',(vp up (F.eval s (F.eval t y))).ne'] <;> ring
  let parts:Fin 3→Set C:=![W,A true,A false]
  let prices:Fin 3→ℝ→C→ℝ:=![gmid,ga true,ga false]
  have fc':Continuous (fun z:ℝ×C=>F.eval z.1 z.2):=fc
  have middleMatch:=the_positive_stationary_gain_on_any_real_overlap_of_a_completed_arm_with_the_genuine_material_middle_is_unique_in_the_same_old_four_dimensional_receiver R c U b B h W wu L lread square F wi f atMiddle
  have agree(up:Bool)(s:ℝ)(y:C)(ym:y∈W)(ya:y∈A up):gmid s y=ga up s y:=
    middleMatch s y ym _ _ ((mid y ym).1 s) ((laws up y ya).1 s) ((mid y ym).2.2.2.2 s) ((laws up y ya).2.2.2.2 s)
  have dis(y:C)(t:y∈A true)(a:y∈A false):False:=Set.disjoint_left.mp sep t a
  have allParts(y:C):∃i,y∈parts i:=by
    rcases Wcov (mem_univ y) with h|h|h
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨0,h⟩
  have inp(i:Fin 3)(s:ℝ)(y:C):F.eval s y∈parts i↔y∈parts i:=by
    fin_cases i
    · exact wi s y
    · exact ai true s y
    · exact ai false s y
  have op(i:Fin 3):IsOpen (parts i):=by fin_cases i; exact wo;exact ao true;exact ao false
  have allLaws(i:Fin 3)(y:C):y∈parts i→(∀s,0<prices i s y) ∧ prices i 0 y=1 ∧ prices i T y=a ∧
       (∀s t,prices i (s+t) y=prices i t y*prices i s (F.eval t y)) ∧ ∀s,sameStationaryNormalFibre H.flow.eval F.eval f s y (prices i s y):=by
    fin_cases i;exact mid y;exact laws true y;exact laws false y
  have overlapAgreement(i j:Fin 3)(s:ℝ)(y:C)(iY:y∈parts i)(jY:y∈parts j):prices i s y=prices j s y:=by
    fin_cases i <;> fin_cases j
    · rfl
    · exact agree true s y iY jY
    · exact agree false s y iY jY
    · exact (agree true s y jY iY).symm
    · rfl
    · exact (dis y iY jY).elim
    · exact (agree false s y jY iY).symm
    · exact (dis y jY iY).elim
    · rfl
  obtain ⟨g,gp,g0,gT,gc,clock,geq,localG⟩:=matching_positive_multipliers_on_a_finite_open_invariant_material_cover_give_one_locally_identical_stationary_clock_on_the_whole_positive_physical_normal_tube H.flow.eval F.eval f parts op allParts inp prices T a allLaws overlapAgreement

  let X:=H.originalPhysicalSeparatedDoubleSurface
  obtain ⟨ch,mn,gms⟩:=the_two_original_marked_axis_readings_of_the_signed_middle_make_the_normal_multiplier_in_that_same_frame_jointly_smooth_near_each_actual_source_and_recipient H B h L leg
  letI :ChartedSpace Ω X:=ch
  letI :IsManifold 𝓘(ℝ,Ω) ∞ X:=mn
  let Z:Set (ℝ×C):=Prod.snd ⁻¹' W
  let q:↥Z→U:=fun z=>⟨z.val.2.val,wu z.property⟩
  let lift:↥Z→ℝ×X:=fun z=>(z.val.1,b (q z))
  let gM:=fun z:ℝ×X=>theGenuineMarkedMiddleGain B h z.1 z.2
  let gW:=fun z:ℝ×C=>gmid z.1 z.2
  have qs:Continuous q:=Continuous.subtype_mk (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) _
  have ls:Continuous lift:=(continuous_fst.comp continuous_subtype_val).prodMk (bc.comp qs)
  have gm(z:↥Z):ContinuousAt gM (lift z):=by
    have mL:b (q z)∈L:=(lread _).2 ⟨z.val.2,subset_closure z.property,wu z.property,rfl⟩
    have nL:H.originalDoubleKillingLabel z.val.1 (b (q z))∈L:=li _ _ mL
    exact (gms (lift z) mL nL).continuousAt
  have cw:ContinuousOn gW Z:=by
    apply continuousOn_iff_continuous_restrict.mpr
    have e:Z.restrict gW=gM ∘ lift:=by funext z;exact expr z.val.1 z.val.2 z.property
    change Continuous (Z.restrict gW)
    rw [e]
    exact continuous_iff_continuousAt.mpr (fun z=>(gm z).comp (f:=lift) ls.continuousAt)
  have ca(up:Bool)(z:ℝ×C)(yi:z.2∈A up):ContinuousAt (fun w:ℝ×C=>ga up w.1 w.2) z:=by
    have c₀:ContinuousAt (v up) z.2:=(vc up z.2 yi).continuousAt ((ao up).mem_nhds yi)
    have jy:(F.eval z.1 z.2)∈A up:=(ai up z.1 z.2).mpr yi
    have c₁:ContinuousAt (v up) (F.eval z.1 z.2):=(vc up _ jy).continuousAt ((ao up).mem_nhds jy)
    have ex:ContinuousAt (fun w:ℝ×C=>Real.exp (κ*w.1)) z:=((continuous_const.mul continuous_fst).rexp).continuousAt
    exact (ex.mul (c₀.comp (f:=Prod.snd) continuousAt_snd)).div (c₁.comp (f:=fun w:ℝ×C=>F.eval w.1 w.2) fc'.continuousAt) (vp up _).ne'
  have gC:Continuous (fun z:ℝ×C=>g z.1 z.2):=by
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨i,yi⟩:=allParts z.2
    apply ContinuousAt.congr_of_eventuallyEq _ (localG i z.1 z.2 yi)
    fin_cases i
    · exact (cw z yi).continuousAt ((wo.preimage continuous_snd).mem_nhds yi)
    · exact ca true z yi
    · exact ca false z yi
  refine ⟨g,gp,g0,gT,gc,clock,gC,?_⟩
  intro s y
  by_cases yM:y∈W
  · have gc':Continuous (g s):=gC.comp (continuous_const.prodMk continuous_id)
    have pa(z:C)(zz:z∈W):g s z=theGenuineMarkedMiddleGain B h s (b ⟨z.val,wu zz⟩):=(geq 0 s z zz).trans (expr s z zz)
    have within:∀ᶠ z:Ω×C in 𝓝 (0,y),0<z.1.1→0<z.1.2→f z∈H.outside:=by
      have a':∀ᶠ z:Ω×C in 𝓝 (0,y),z.1.1<ε:=(continuous_fst.comp continuous_fst).continuousAt.eventually (gt_mem_nhds ep)
      have b':∀ᶠ z:Ω×C in 𝓝 (0,y),z.1.2<ε:=(continuous_snd.comp continuous_fst).continuousAt.eventually (gt_mem_nhds ep)
      filter_upwards [a',b'] with z sa sb r q
      exact (pos z.1 r sa q sb).1 z.2
    exact the_same_genuine_stationary_flow_and_reciprocal_observer_gain_on_the_attained_middle_move_all_nearby_angular_labels_and_both_normal_coordinates_jointly_in_the_original_glued_reader R c P U b act B h hp sys F fr W wo wu wi f s (g s) y yM (cTime s) gc'.continuousAt (gp s) pa within (fun z zh=>views none z zh)
  · have arm:∀up,y∈A up→samePhysicalJointAngularBoostGerm H.flow.eval F.eval f s y (g s):=by
      intro up ay
      have Aloc:∀ᶠ z:Ω×C in 𝓝 (0,y),z.2∈A up:=continuous_snd.continuousAt.eventually ((ao up).mem_nhds ay)
      filter_upwards [Aloc,fullLaw up s y ay] with z za moved
      intro sa sb
      have same:g s z.2=ga up s z.2:=by
        cases up
        · exact geq 2 s z.2 za
        · exact geq 1 s z.2 za
      change H.flow.eval s (f z)=f ((g s z.2*z.1.1,z.1.2/g s z.2),F.eval s z.2)
      rw [same];exact moved sa sb
    rcases Wcov (mem_univ y) with ya|ya|ym
    · exact arm true ya
    · exact arm false ya
    · exact (yM ym).elim
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_stationary_time_on_the_entire_partly_missing_physical_tube_is_joint_in_the_actual_angular_label_and_the_two_positive_normal_legs_and_its_multiplier_is_jointly_continuous
