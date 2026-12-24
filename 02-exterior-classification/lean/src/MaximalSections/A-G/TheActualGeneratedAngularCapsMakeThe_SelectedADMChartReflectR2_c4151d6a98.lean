import C30RTod5TheOriginalAngularFieldsAndSignedRadiusProduceAllThreeCapsOnTheirOwnTruncationR5
import C30RTod5TheActualInterpolatedDoubleKeepsItsOwnRawAndModelReflectionAcrossAllRoomsR3
import C30RTod5TheGeometricSignedRoomReflectionIsTheSameStationaryActionInEverySelectedChartR5

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M U : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U] [ChartedSpace SpaceModel U] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}
variable {K : Set (C30RBase H)} {d : K→ℝ} {T E N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype N]
variable {D : RestActualOriginalPhysicalEndReceipt H τ} {Q : ActualNormalizedErnstPotentials H}
  {A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T E}
  {L : (ℝ×E)≃L[ℝ]SpaceModel} {S₀ : Set ℝ}
  {R : C30RTod5ActualSameTruncationShellRoster A L N}

namespace C30RTod5OriginalAngularCapSeed

/-- The four written coefficients of the generated model depend
only on the same unsigned physical radial gap and the same angle.
This calculation does not reverse an angular drift or replace the
physical radial differential by the derivative of the rounded
coefficient. -/
theorem originalGeneratedCapsDependOnlyOnTrueAbsoluteGapAndAngle
    (P : C30RTod5OriginalAngularCapSeed R S₀) (j : T) (s : ℝ) (u v : SpaceModel)
    (h : |(L.symm u).1|=|(L.symm v).1|) (θ : (L.symm u).2=(L.symm v).2) :
    let B := P.producesIntrinsicCaps
    B.timeWeight j (s,u)=B.timeWeight j (s,v) ∧
    B.radialWeight j (s,u)=B.radialWeight j (s,v) ∧
    B.screen j (s,u)=B.screen j (s,v) ∧ B.drift j (s,u)=B.drift j (s,v) := by
  let i := R.label j
  let b (w : SpaceModel) : ℝ :=
    match P.kind i with
    | .asymptoticallyFlat =>
      c30rTod5TrueOuterRadius (P.scale i) (3*P.scale i-|(L.symm w).1/P.gapUnits i|)
    | _ => c30rTod5PhysicalSignedEndRadius (P.scale i) ((L.symm w).1/P.gapUnits i)
  let α (w : SpaceModel) : ℝ×E := (s,(L.symm w).2)
  have ha : α u=α v := Prod.ext rfl θ
  have det : |(L.symm u).1/P.gapUnits i|=|(L.symm v).1/P.gapUnits i| := by
    rw [abs_div,abs_div,h]
  have rb : b u=b v := by
    unfold b c30rTod5PhysicalSignedEndRadius
    cases P.kind i <;> rw [det]
  let a (w : SpaceModel) : ℝ := (P.timeUnits i)^2 *
    (match P.kind i with
    | .asymptoticallyFlat => c30rTod5TrueADMEndH s/(c30rTod5TrueADMEndQ s)^2
    | .nondegenerate => P.Γ j (α w)*(P.κ i*b w)^2
    | .degenerate => P.Γ j (α w)*(b w)^2)
  let r (w : SpaceModel) : ℝ :=
    (match P.kind i with
     | .asymptoticallyFlat => c30rTod5TrueADMEndH s
     | .nondegenerate => P.Γ j (α w)
     | .degenerate => P.Γ j (α w)/(b w)^2)/(P.gapUnits i)^2
  let γ (w : SpaceModel) : E→L[ℝ]E→L[ℝ]ℝ :=
    (match P.kind i with
     | .asymptoticallyFlat => c30rTod5TrueADMEndH s*(b w)^2
     | _ => (1:ℝ)) • P.γ j (α w)
  let Z (w : SpaceModel) : E := (P.timeUnits i) •
    (match P.kind i with
    | .asymptoticallyFlat => 0
    | .nondegenerate => P.Y j (α w)
    | .degenerate => P.Y j (α w)+b w • P.W j (α w))
  change a u=a v ∧ r u=r v ∧ γ u=γ v ∧ Z u=Z v
  simp only [a,r,γ,Z,ha,rb] <;> trivial

/-- The same native physical filling gives its own stationary
reflection action in any selected sharp atlas. In particular its
geometric copy swap supplies the isometry input for uniqueness of
the actual compact maximal equation, with no extra model symmetry
input. -/
theorem actualGeneratedPhysicalDoubleReflectsEveryNativeADMChart
    (P : C30RTod5OriginalAngularCapSeed R S₀)
    (W : C30RTod5PhysicalEndModelsForTheSameRadialRoster D Q A L R S₀)
    (wm : W.model=P.producesIntrinsicCaps.writtenModel)
    (old : Bool×C30RBase H) (terminal : T) (s : ℝ) (S : s∈S₀)
    (A' : ActualSpatialMetricAtlas (ActualFillingDouble d))
    (G : ActualFillingNativeADMAtlas A') (μ : ℝ)
    (j : ActualFillingDouble d→C30RTod5SignedFillIndex H T)
    (chart : ∀ p,A'.chart p=(A.closedWrittenDoubleCover.repackNative L).chart (j p))
    (field : ∀ p y,y∈(A'.chart p).target→
      G.metricAt μ p (actualFillingNativeADMRead p y)=(W.actualWholePhysicalFill old terminal).actualTensor s (j p) y) :
    let C := A.closedWrittenDoubleCover.repackNative L
    letI : ChartedSpace SpaceModel (ActualFillingDouble d) := C.sameChartedSpace d
    C30RTod5TrueStationarySpatialAction A' G μ (actualFillingDoubleReflect d) := by
  intro C
  letI : ChartedSpace SpaceModel (ActualFillingDouble d) := C.sameChartedSpace d
  letI : T2Space (C30RBase H) := H.actualOutsideOrbitT2
  let Rf := A.repackedNativeReflection L
  let B := P.producesIntrinsicCaps
  have model :
    ∀ j : T,∃ (a r : ℝ×E→ℝ) (γ : (ℝ×E)→E→L[ℝ]E→L[ℝ]ℝ) (Z : (ℝ×E)→E),
      ∀ (x : ActualFillingDouble d),x∈(C.chart (.inr j)).source→x.val.2∈R.side (R.label j)→
        ∀ u v,
        let y := L.symm (C.chart (.inr j) x)
        let w := (|y.1|,y.2)
        actualFillingPair4 (W.model j s (C.chart (.inr j) x)) u v=
          c30rTod5StationaryPhysicalCappedTube (a w) (r w) (γ w) (Z w)
            (c30rTod5TrueSignedTubeColumns L u) (c30rTod5TrueSignedTubeColumns L v) := by
    intro j
    refine ⟨fun w=>B.timeWeight j (s,L w),fun w=>B.radialWeight j (s,L w),
      fun w=>B.screen j (s,L w),fun w=>B.drift j (s,L w),?_⟩
    intro x X _ u v y w
    let z := C.chart (.inr j) x
    have Z : z∈(C.chart (.inr j)).target := (C.chart (.inr j)).map_source X
    have ym : L.symm (L w)=w := L.symm_apply_apply w
    have a : |(L.symm z).1|=|(L.symm (L w)).1| := by
      rw [ym]
      exact (abs_abs (L.symm z).1).symm
    have r : (L.symm z).2=(L.symm (L w)).2 := by rw [ym]
    obtain ⟨a',r',g',z'⟩ := P.originalGeneratedCapsDependOnlyOnTrueAbsoluteGapAndAngle j s z (L w) a r
    change actualFillingPair4 (W.model j s z) u v=
      c30rTod5StationaryPhysicalCappedTube (B.timeWeight j (s,L w)) (B.radialWeight j (s,L w))
        (B.screen j (s,L w)) (B.drift j (s,L w))
        (c30rTod5TrueSignedTubeColumns L u) (c30rTod5TrueSignedTubeColumns L v)
    rw [wm,←a',←r',←g',←z']
    exact (B.actualModelRead j s z S Z).2 u v
  have reflection := W.actualCompleteFillingReflection old terminal s S model
  have atHome (x : ActualFillingDouble d) :
      ∃ i,x∈(C.chart i).source ∧
        (W.actualWholePhysicalFill old terminal).actualTensor s i (C.chart i x)=
          (Rf.physicalBlock i).transpose*(W.actualWholePhysicalFill old terminal).actualTensor s (Rf.other i)
            (C.chart (Rf.other i) (actualFillingDoubleReflect d x))*Rf.physicalBlock i := by
    obtain ⟨i,I⟩ := C.cover x
    exact ⟨i,I,reflection i x I⟩
  exact Rf.reflects_the_same_filled_physical_metric_in_each_selected_chart
    (W.actualWholePhysicalFill old terminal) s S atHome A' G μ j chart field

end C30RTod5OriginalAngularCapSeed
end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.C30RTod5OriginalAngularCapSeed.originalGeneratedCapsDependOnlyOnTrueAbsoluteGapAndAngle
#print axioms EMClassification.Tod4.C30RTod5OriginalAngularCapSeed.actualGeneratedPhysicalDoubleReflectsEveryNativeADMChart
