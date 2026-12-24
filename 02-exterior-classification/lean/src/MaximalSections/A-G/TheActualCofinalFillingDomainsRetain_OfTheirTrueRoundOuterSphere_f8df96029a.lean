import C30RTod5TheActualMatchedRimPacketsGiveTheWholeCofinalFillingAtlasTogetherWithTheExactPhysicalCappingAndSwitchScales
import C30RTod5TheSameActualTerminalChartKeepsBothTheNativeInnerAngleStructuresAndTheTrueRoundOuterSphereSmoothlyR3

namespace EMClassification.Tod4
open Set Filter Function Topology 
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {I:Type v} {Y:I→Type u}[∀i,TopologicalSpace (Y i)]
local notation "Q" => OrbitSpace H.flow H.outside
local notation "Idx" => Option I
local notation "Ω" => (ℝ×ℝ)



theorem c30rTod5_the_actual_cofinal_terminal_domains_keep_their_exact_inner_native_atlas_and_both_true_outer_round_directions
    [Finite I][∀i,CompactSpace (Y i)]
    (adm:RestActualOriginalPhysicalEndReceipt H τ)
    (C₀:ActualGraphNativeLogClockCollars Q Idx)
    (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) C₀ (some i))
    (C:ActualGraphNativeLogClockCollars Q Idx)
    (outer:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(B:ℝ)(m:Idx→ℝ)
    (ot:outer.target=Ioi (Real.log B)×ˢ(univ:Set ActualEndUnitSphere))
    (oroom:(C.room none:Set Q)=outer.source)(odepth:C.depth none=(fun q=>(outer q).1))
    (oSmooth:letI:=H.actualOrbitChartedSpace
      letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
      ContMDiffOn CutModel (RModel.prod (𝓡 2)) ∞ outer outer.source ∧
        ContMDiffOn (RModel.prod (𝓡 2)) CutModel ∞ outer.symm outer.target)
    (inner:∀i,(C.room (some i):Set Q)=(U i).chart.source ∧ C.start (some i)=(U i).cut ∧
      C.depth (some i)=fun q=>((U i).chart q).1):
    letI:=H.actualOrbitChartedSpace
    ∃ (A:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(L:(ℝ×Ω)≃L[ℝ]SpaceModel),
      (A.log none).source=outer.source ∧ (∀q,A.log none q=((outer q).1,ULift.up (outer q).2)) ∧
      (∀i,A.log (some i)=(U i).chart) ∧
      (∀i,A.ch (some i)=(U i).charted) ∧
      (letI:ChartedSpace (EuclideanSpace ℝ (Fin 2)) (C30RTod5SharpRimAngle Y (none:Idx)):=A.ch none
       letI:ChartedSpace (EuclideanSpace ℝ (Fin 2)) (ULift.{u} ActualEndUnitSphere):=A.ch none
       let E:=𝓘(ℝ,EuclideanSpace ℝ (Fin 2))
       let F : C30RTod5SharpRimAngle Y (none:Idx) ≃ₜ ActualEndUnitSphere := Homeomorph.ulift
       ContMDiff E (𝓡 2) ∞ (F:C30RTod5SharpRimAngle Y none→ActualEndUnitSphere) ∧
         ContMDiff (𝓡 2) E ∞ (F.symm:ActualEndUnitSphere→C30RTod5SharpRimAngle Y none)) ∧
      C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C A m L:=by
  classical
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  letI:T2Space Q:=H.actualOutsideOrbitT2
  letI:SecondCountableTopology Q:=H.actualOutsideOrbitSecondCountable
  letI:SimplyConnectedSpace H.actualOutsideOpen:=H.actualOutside_simplyConnected
  obtain ⟨_,_,product,productSmooth,_,_,_⟩:=H.actualSmoothAffineProduct
  have surj:Surjective (fun x:H.actualOutsideOpen=>(product x).2):=by
    intro z
    exact ⟨product.symm (0,z),congrArg Prod.snd (product.apply_symm_apply (0,z))⟩
  have pre:IsPreconnected (univ:Set Q):=by
    have h:=isPreconnected_univ.image (fun x:H.actualOutsideOpen=>(product x).2)
      (continuous_snd.comp productSmooth.continuous).continuousOn
    rw [image_univ,surj.range_eq] at h
    exact h
  letI:PreconnectedSpace Q:=⟨pre⟩
  letI:Fintype Idx:=Fintype.ofFinite Idx
  letI:∀i,ChartedSpace Ω (Y i):=fun i=>(U i).charted
  letI:∀i,IsManifold 𝓘(ℝ,Ω) ∞ (Y i):=fun i=>(U i).manifold
  obtain ⟨A,_,_,src,depth,inside,chEq,_,_,_,_,so,si⟩:=
    c30rTod5_the_same_actual_inner_and_outer_packets_retains_their_given_angle_models_and_literal_terminal_readers
      Y outer (Real.log B) ot oSmooth.1 oSmooth.2 (fun i=>(U i).chart) (fun i=>(U i).low)
      (fun i=>(U i).target) (fun i=>(U i).smooth.1) (fun i=>(U i).smooth.2)
  letI:=A.ch
  have room(i:Idx):(C.room i:Set Q)=(A.log i).source:=by
    cases i with
    | none=>exact oroom.trans src.symm
    | some i=>rw [inside i];exact (inner i).1
  have read(i:Idx):C.depth i=(fun q=>(A.log i q).1):=by
    cases i with
    | none=>
      funext q
      exact (congrFun odepth q).trans (congrArg Prod.fst (depth q)).symm
    | some i=>rw [inside i];exact (inner i).2.2
  let L:(ℝ×Ω)≃L[ℝ]SpaceModel:=ContinuousLinearEquiv.ofFinrankEq (by
    simp [SpaceModel,Module.finrank_prod])
  obtain ⟨v,v₀⟩:=NormedSpace.exists_lt_norm ℝ SpaceModel 0
  let y₀:ActualEndUnitSphere:=⟨‖v‖⁻¹ • v,by
    change dist (‖v‖⁻¹ • v) (0:SpaceModel)=1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr v₀.le),inv_mul_cancel₀ v₀.ne']⟩
  refine ⟨A,L,src,depth,inside,chEq,⟨so,si⟩,?_⟩
  exact c30rTod5_one_genuine_cofinal_sequence_has_its_actual_full_signed_gap_and_exact_prescribed_physical_ratios
    C A.log A.base m A.target room read c30rTod5IsOriginalAFLabel A.angle
    (fun i y=>⟨y,A.angleCover i y⟩) A.logSmooth A.invSmooth A.angleSmooth A.angleInvSmooth
    L none (ULift.up y₀)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_cofinal_terminal_domains_keep_their_exact_inner_native_atlas_and_both_true_outer_round_directions