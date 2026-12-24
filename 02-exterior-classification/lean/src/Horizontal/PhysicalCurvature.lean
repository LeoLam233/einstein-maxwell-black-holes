import C30RSeatHorizontalGenuineGram
import integration_tod3.StationaryActualTwistUnshiftedAF
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}


theorem c30rGlobalPhysicalThetaAlternates (Q:ActualNormalizedErnstPotentials H) (s:ℝ):
    IsAlternating (actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s) := by
  intro y u
  have t:=actualCorrectedTwistTwo_alternating H Q.o Q.a Q.b y u
  have k:=actual_originalKilling_alternating H y u
  have d:=actualOrientedDual_isAlternating Q.o H.g H.F y u
  have f:=H.F_alt y u
  change (s-1)*(_*((actualOriginalKillingTensor H y) u u-2*(Q.a y*(H.F y u u)+Q.b y*(actualOrientedDual Q.o H.g H.F y u u)))+
    _*(actualCorrectedTwistTwo H Q.o Q.a Q.b y u u))=0
  rw [k,f,d,t];ring

theorem c30rPhysicalThetaSkew (Q:ActualNormalizedErnstPotentials H) (s:ℝ) (y:M) (u v:TVec y):
    actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s y u v= -actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s y v u := by
  let B:=actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s y
  have alt (w:TVec y):B w w=0:=c30rGlobalPhysicalThetaAlternates Q s y w
  have z:=alt (u+v)
  simp only [map_add,_root_.add_apply,alt,zero_add,add_zero] at z
  change B u v= -B v u
  linarith only [z]

/-- The physical prescribed one-form w_sp on this very height graph,
not any one of the gauge primitives used to perform the rotation. -/
def c30rTruePrescribedSpatialOne (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (w:SpaceModel→ℝ) (i:Ix3) (b:SpaceModel):ℝ:=
  let y:=c30rLocalGraphInSpacetime D p w b
  let J:=mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p w) b
  (-(c30rSourceLambda s)) * c30rGlobalL Q s y * H.g y (H.T y) (J (endUnitAxis i))

/-- Gauge-free horizontal curvature (d w_sp - iota*Theta)/a of the
original gravity/Maxwell fields on the actual graph. -/
def c30rTrueHorizontalCurvature (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (w:SpaceModel→ℝ) (b:SpaceModel):Matrix Ix3 Ix3 ℝ :=
  let J:=mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p w) b
  let y:=c30rLocalGraphInSpacetime D p w b
  let Θ:=actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s y
  let v:=c30rTruePrescribedSpatialOne D Q p s w
  Matrix.of (fun i j=>(fderiv ℝ (v j) b (endUnitAxis i)-fderiv ℝ (v i) b (endUnitAxis j)-
    Θ (J (endUnitAxis i)) (J (endUnitAxis j)))/Real.sqrt (1-s^2))

theorem c30rTrueHorizontalCurvatureSkew (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (w:SpaceModel→ℝ) (b:SpaceModel) (i j:Ix3):
    c30rTrueHorizontalCurvature D Q p s w b i j= -c30rTrueHorizontalCurvature D Q p s w b j i := by
  let Θ:=actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s (c30rLocalGraphInSpacetime D p w b)
  let J:=mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p w) b
  let E:=fun i:Ix3=>J (endUnitAxis i)
  let V:=c30rTruePrescribedSpatialOne D Q p s w
  change (_-_-Θ (E i) (E j))/_= -((_-_-Θ (E j) (E i))/_)
  rw [show Θ (E i) (E j)= -Θ (E j) (E i) from c30rPhysicalThetaSkew Q s _ _ _];ring

#print axioms c30rTrueHorizontalCurvatureSkew
end
end EMClassification.Tod4
