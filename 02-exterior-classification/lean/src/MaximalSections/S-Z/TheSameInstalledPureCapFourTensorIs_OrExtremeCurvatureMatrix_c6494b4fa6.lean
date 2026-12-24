import C30RTod5TheActualPureInnerCapReadsItsCurrentPhysicalFourPairInItsUnroundedSignedRadiusAtEverySelectedParameter
import C30RTod5TheExactOriginalInnerCapPairIsTheSameNativeFourMatrixWithItsTrueRadialAndTwoMovingAngularSlotsR3

namespace EMClassification.Tod4
open Set Function Filter Topology Matrix
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false

local notation "Ang"=>ℝ×ℝ
variable {M S T I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [Fintype I]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
 {K:Set (C30RBase H)}{d:K→ℝ}
 {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T Ang}
 {L:(ℝ×Ang)≃L[ℝ]SpaceModel}
 {R:C30RTod5ActualSameTruncationShellRoster A L I}

def c30rTod5CurrentInstalledPureInnerCurvatureMatrix
    {band:Set ℝ} (P:C30RTod5OriginalAngularCapSeed R band)(s:ℝ)(j:T)(z:SpaceTimeModel):Matrix Ix4 Ix4 ℝ:=
  let y:Ang:=(z 2,z 3)
  let r:=c30rTod5PhysicalSignedEndRadius (P.scale (R.label j)) (z 1)
  let G:=P.Γ j (s,y)
  let γ:=c30rTod5WrittenSymmetricPlaneGram (fun q=>P.γ j (s,q)) y
  let Y:=c30rTod5DegenerateAngleSlots (P.Y j (s,y))
  let W:=c30rTod5DegenerateAngleSlots (P.W j (s,y))
  match P.kind (R.label j) with
  | .nondegenerate=>c30rTod5RindlerStationaryPhysicalMatrix G (P.κ (R.label j)*r) γ Y
  | _=>c30rTod5DegenerateStationaryPhysicalMatrix G r γ W Y

set_option maxHeartbeats 0 in
/-- On the same genuine pure cap for any selected parameter, writing the signed physical gap
as the spatial radial coordinate makes the actual installed
four-tensor the corresponding rotating Rindler or extreme
curvature model, exactly at every original angle. -/
theorem c30rTod5_the_same_installed_inner_cap_four_tensor_pulls_back_to_its_current_literal_power_curvature_model_at_each_selected_parameter
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    {band:Set ℝ} (P:C30RTod5OriginalAngularCapSeed R band)
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q A L R band)
    (s:ℝ)(hs:s∈band)
    (old:Bool×C30RBase H)(terminal:T)(j:T)
    (same:W.model j=P.producesIntrinsicCaps.writtenModel j)
    (inner:P.kind (R.label j)≠.asymptoticallyFlat)(clock:P.timeUnits (R.label j)=1)
    (F:SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (col:∀v:SpaceTimeModel,actualAxisRepack (F v)=(v 0,L (P.gapUnits (R.label j)*v 1,(v 2,v 3))))
    (z:SpaceTimeModel)(x:ActualFillingDouble d)(cap:x∈R.physicalRoom (.cap j)):
    let C:=A.closedWrittenDoubleCover.repackNative L
    let y:=(actualAxisRepack (F z)).2
    (x∈(C.chart (.inr j)).source ∧ C.chart (.inr j) x=y)→
    ∀u v:SpaceTimeModel,
      actualFillingPair4 ((W.actualWholePhysicalFill old terminal).actualTensor s (.inr j) y) (F u) (F v)=
        actualFillingPair4 (c30rTod5CurrentInstalledPureInnerCurvatureMatrix P s j z) u v :=by
  intro C y h u v
  obtain ⟨src,read⟩:=h
  let l:=P.gapUnits (R.label j)
  have lp:l≠0:=(P.gapUnitsPos (R.label j)).ne'
  let θ:Ang:=(z 2,z 3)
  have hy:L.symm y=(l*z 1,θ):=by
    change L.symm (actualAxisRepack (F z)).2=_
    rw [col z]
    exact L.symm_apply_apply _
  let yOld:=C.chart (.inr j) x
  have ry:L.symm yOld=(l*z 1,θ):=by rw [show yOld=y from read,hy]
  let r:=c30rTod5PhysicalSignedEndRadius (P.scale (R.label j)) (z 1)
  have ρ:c30rTod5PhysicalSignedEndRadius (P.scale (R.label j)) ((L.symm yOld).1/l)=r:=by
    rw [ry]
    change c30rTod5PhysicalSignedEndRadius (P.scale (R.label j)) ((l*z 1)/l)=r
    rw [mul_div_cancel_left₀ _ lp]
  let a (v:SpaceTimeModel):ℝ×ℝ×Ang:=
    ((actualAxisRepack (F v)).1,(L.symm (actualAxisRepack (F v)).2).1/l,(L.symm (actualAxisRepack (F v)).2).2)
  have ca(v:SpaceTimeModel):a v=c30rTod5CapOriginalFourLeg v:=by
    dsimp only [a,c30rTod5CapOriginalFourLeg]
    rw [col v]
    change (v 0,(L.symm (L (l*v 1,(v 2,v 3)))).1/l,(L.symm (L (l*v 1,(v 2,v 3)))).2)=(v 0,v 1,v 2,v 3)
    rw [L.symm_apply_apply]
    change (v 0,l*v 1/l,v 2,v 3)=_
    rw [mul_div_cancel_left₀ _ lp]
  let Γ:=P.Γ j (s,θ)
  let g:=P.γ j (s,θ)
  let Y:=P.Y j (s,θ)
  let V:=P.W j (s,θ)
  have sz:(s,θ)∈band×ˢ(Prod.snd '' (A.terminal j).target):=by
    have xd:L.symm yOld∈(A.writtenDoubleChart (.inr j)).target:=
      (A.closedWrittenDoubleCover.repackNativeChart_target L (.inr j) yOld).mp ((C.chart (.inr j)).map_source src)
    change actualFillingAbsCollarCoord (L.symm yOld)∈(A.terminal j).target at xd
    refine ⟨hs,?_⟩
    exact ⟨_,xd,by change (L.symm yOld).2=θ;rw [ry]⟩
  have gs:∀u v,g u v=g v u:=(P.positive j (s,θ) sz).2.1
  have four:=c30rTod5_the_original_fully_read_signed_cap_pairs_are_literally_the_genuine_rindler_and_degenerate_stationary_matrices
    Γ r (P.κ (R.label j)) g gs Y V u v
  have oldRead:=
    (c30rTod5_the_same_installed_pure_inner_cap_reads_its_current_stationary_four_pair_at_each_actual_parameter_with_exactly_one_signed_radial_unit
      N Q P W s hs old terminal j same inner clock x cap src).2
  cases k:P.kind (R.label j) with
  | asymptoticallyFlat=>exact (inner k).elim
  | nondegenerate=>
    rw [if_pos k] at oldRead
    have O:=oldRead (F u) (F v)
    change actualFillingPair4 ((W.actualWholePhysicalFill old terminal).actualTensor s (.inr j) yOld) (F u) (F v)=
      c30rTod5StationaryPhysicalCappedTube
        (P.Γ j (s,(L.symm yOld).2)*(P.κ (R.label j)*c30rTod5PhysicalSignedEndRadius (P.scale (R.label j)) ((L.symm yOld).1/l))^2)
        (P.Γ j (s,(L.symm yOld).2)) (P.γ j (s,(L.symm yOld).2)) (P.Y j (s,(L.symm yOld).2)) (a u) (a v) at O
    rw [ρ,show (L.symm yOld).2=θ from congrArg Prod.snd ry,ca u,ca v,show yOld=y from read] at O
    rw [O]
    symm
    simpa only [c30rTod5CurrentInstalledPureInnerCurvatureMatrix,k,c30rTod5WrittenSymmetricPlaneGram,Γ,g,θ,r,Y,V] using four.1
  | degenerate=>
    have nd:P.kind (R.label j)≠.nondegenerate:=fun h=>by rw [k] at h;cases h
    rw [if_neg nd] at oldRead
    have O:=oldRead (F u) (F v)
    change actualFillingPair4 ((W.actualWholePhysicalFill old terminal).actualTensor s (.inr j) yOld) (F u) (F v)=
      c30rTod5StationaryPhysicalCappedTube
        (P.Γ j (s,(L.symm yOld).2)*(c30rTod5PhysicalSignedEndRadius (P.scale (R.label j)) ((L.symm yOld).1/l))^2)
        (P.Γ j (s,(L.symm yOld).2)/(c30rTod5PhysicalSignedEndRadius (P.scale (R.label j)) ((L.symm yOld).1/l))^2)
        (P.γ j (s,(L.symm yOld).2))
        (P.Y j (s,(L.symm yOld).2)+(c30rTod5PhysicalSignedEndRadius (P.scale (R.label j)) ((L.symm yOld).1/l)) • P.W j (s,(L.symm yOld).2))
        (a u) (a v) at O
    rw [ρ,show (L.symm yOld).2=θ from congrArg Prod.snd ry,ca u,ca v,show yOld=y from read] at O
    rw [O]
    symm
    simpa only [c30rTod5CurrentInstalledPureInnerCurvatureMatrix,k,c30rTod5WrittenSymmetricPlaneGram,Γ,g,θ,r,Y,V] using four.2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_installed_inner_cap_four_tensor_pulls_back_to_its_current_literal_power_curvature_model_at_each_selected_parameter
