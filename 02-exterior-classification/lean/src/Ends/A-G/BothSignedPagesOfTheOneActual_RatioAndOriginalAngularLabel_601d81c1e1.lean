import C30RTod5EachTrueSignedInnerCoordinateReadsTheLiteralOldOrbitByItsOwnUnroundedPhysicalRadiusOnItsEntireOpenGerm
import C30RSeatEndsTheCanonicalRawTensorInEveryActualPositiveSignedSwitchEqualsThePhysicalPullbackOnTheEntireSpaceTimeGermAtEveryParameterAndInEveryTrueScaledChartR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod4 Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M U I:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace U][ChartedSpace SpaceModel U]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ U][Fintype I]
 {H:ClassificationInput (M:=M) (S:=U)}{τ:ℝ}
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]{J:I→Type*}

def actualNativeSignedPhysicalSwitchPoint {C:Type*}[TopologicalSpace C] (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
 (θ:OpenPartialHomeomorph C Ω)(ε g side t u:ℝ)(y:C):E:=
 actualAxisRepack.symm (t,L (side*g*ε*(u-1/4),θ y))

/-- At either sign of the signed gap the true unrounded radius is exactly
ε times the ratio. The filled chart reads the original material orbit,
not a replacement chart on a different cap. -/
theorem the_explicit_coordinates_of_either_signed_positive_switch_page_recover_the_original_stationary_event_at_its_literal_material_radius_and_mark
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    (e:∀i,OpenPartialHomeomorph (C30RBase H) (ℝ×Y i))(c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)
    (θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω){φ:I→ℝ→ℝ}(D:C30RTod5SamePhysicalCutRadius e c φ)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)
    (A:ActualFillingOriginalInteriorAndTerminalCharts
      (D.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→C30RBase H)) (C30RBase H) (Σ i,J i) Ω)
    (dom:∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)
    (read:∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)
    (j:Σ i,J i)(g:ℝ)(gp:0<g)(shape:∀u,(p j.1) u=g*(Real.exp (-u)-Real.exp (-(c j.1))))
    (side t u:ℝ)(sg:|side|=1)(ru:1/4≤u)(y:Y j.1)(ys:y∈(θ j.1 j.2).source):
    let C:=A.closedWrittenDoubleCover.repackNative L
    let ε:=c30rTod5OriginalRatioScale false (c j.1)
    let x:=actualNativeSignedPhysicalSwitchPoint L (θ j.1 j.2) ε g side t u y
    0<ε→(actualAxisRepack x).2∈(C.chart (.inr j)).target→
    c30rTod5NativeSignedAffineRadius false ε g (L.symm (actualAxisRepack x).2).1=ε*u ∧
    c30rTod5TrueOriginalSpacetimeWriterOfSignedRoom N C (.inr j) x=(N.product (t,(e j.1).symm (-Real.log (ε*u),y))).val :=by
  intro C ε x ep room
  let b:=side*g*ε*(u-1/4)
  have rep:actualAxisRepack x=(t,L (b,(θ j.1 j.2) y)):=actualAxisRepack.apply_symm_apply _
  have use:L (b,(θ j.1 j.2) y)∈(C.chart (.inr j)).target:=by rwa [rep] at room
  have old:=c30rTod5_each_inner_terminal_chart_reads_its_inverse_at_the_actual_log_of_its_whole_signed_physical_radius e c p θ D L A dom read j g gp shape _ use
  have ab:|b|=g*ε*(u-1/4):=by
    simp only [b,abs_mul,sg,one_mul,abs_of_pos gp,abs_of_pos ep,abs_of_nonneg (sub_nonneg.mpr ru)]
  have rr:c30rTod5NativeSignedAffineRadius false ε g b=ε*u:=by
    change ε/4+|b|/g=_
    rw [ab];field_simp [gp.ne'] <;> ring
  constructor
  · simpa only [rep,L.symm_apply_apply] using rr
  · have qo:=old.2.2.2.2.2.1
    change (e j.1).symm (-Real.log (c30rTod5NativeSignedAffineRadius false ε g (L.symm (L (b,(θ j.1 j.2) y))).1),
       (θ j.1 j.2).symm (L.symm (L (b,(θ j.1 j.2) y))).2)=_ at qo
    simp only [L.symm_apply_apply,rr,(θ j.1 j.2).left_inv ys] at qo
    change (N.product ((actualAxisRepack x).1,c30rTod5TrueOriginalOrbitReaderOfSignedRoom C (.inr j) (actualAxisRepack x).2)).val=_
    rw [rep]
    exact congrArg (fun q=>(N.product (t,q)).val) qo.symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_explicit_coordinates_of_either_signed_positive_switch_page_recover_the_original_stationary_event_at_its_literal_material_radius_and_mark
