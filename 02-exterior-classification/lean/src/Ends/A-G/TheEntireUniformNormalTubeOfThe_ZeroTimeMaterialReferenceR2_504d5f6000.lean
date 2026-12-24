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
def ActualUniformNormalTubeWithItsOriginalAngularMotionAndRealTime {H:ClassificationInput (M:=M) (S:=S)}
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
          (∀s t y,g (s+t) y=g t y*g s (F₀.eval t y)) ∧ ∀s y,sameStationaryNormalFibre H.flow.eval F₀.eval f s y (g s y)

theorem the_same_complete_uniform_physical_normal_tube_of_a_partly_missing_original_component_reads_its_actual_stationary_time_on_every_positive_fibre_with_its_true_angular_motion_and_periodic_price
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
    (tube:ActualUniformNamedTubeWithAllItsPhysicalReaderGerms R c P k U b B h K V T a A W):
    ActualUniformNormalTubeWithItsOriginalAngularMotionAndRealTime R c P k U b B h K V T a A W F:=by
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
  obtain ⟨gmid,mid⟩:=throughout_the_attained_middle_of_the_very_same_uniform_physical_tube_its_true_stationary_time_carries_one_original_label_and_the_two_reciprocal_normal_components_with_the_measured_gain R c P U b act B h hp sys T a pMid F fr W wu wi f inside atMiddle
  let κ:=Real.log a/T
  have one(up:Bool):∃v:C→ℝ,(∀y,0<v y) ∧ ∀s y,y∈A up→sameStationaryNormalFibre H.flow.eval F.eval f s y (Real.exp (κ*s)*v y/v (F.eval s y)):=by
    obtain ⟨_,_,_,_,vc,inv,arm⟩:=dat up
    exact over_one_invariant_signed_arm_the_very_same_glued_tube_transports_its_normal_fibres_by_every_real_original_stationary_time R c P k U b up (V up) inv T a hk B h _ (D up) (write up) arm F fr (A up) (av up) (ai up) f (atArm up)
  choose v vp vlaw using one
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
  refine an_invariant_cover_by_the_original_material_middle_and_two_signed_arms_pays_one_positive_stationary_gain_and_its_cocycle_on_the_same_whole_normal_tube H.flow.eval F.eval f parts ?_ ?_ prices T a ?_
  · intro y
    rcases Wcov (mem_univ y) with h|h|h
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨0,h⟩
  · intro i s y;fin_cases i
    · exact wi s y
    · exact ai true s y
    · exact ai false s y
  · intro i y;fin_cases i
    · exact mid y
    · exact laws true y
    · exact laws false y
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_complete_uniform_physical_normal_tube_of_a_partly_missing_original_component_reads_its_actual_stationary_time_on_every_positive_fibre_with_its_true_angular_motion_and_periodic_price
