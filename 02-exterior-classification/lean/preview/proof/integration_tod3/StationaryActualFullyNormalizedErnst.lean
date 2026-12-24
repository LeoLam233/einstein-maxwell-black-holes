import integration_tod3.StationaryActualTwistTailNormalize
import integration_tod3.StationaryActualTwistUnshiftedAF
import integration_tod3.StationaryActualLocalActionFromPhysicalInput

/-! The global potentials that drive the original C30R §5 action.
All three additive constants are fixed on one selected physical
end; the true globally shared corrected H is retained. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci StationaryTransform Tod4
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

structure ActualNormalizedErnstPotentials (H : ClassificationInput (M:=M) (S:=S)) where
  x₀ : SpaceModel
  p₀ : H.outside
  far : H.R<‖x₀‖
  physicalPoint : p₀.val=H.tailSweep (0,x₀)
  o : ActualOrientationOn H.outside
  orientation : 0<o.sign p₀.val (extChartAt STModel p₀.val p₀.val)*
    (writtenCoordMatrix (originalEndWrittenFrame H p₀.val 0 x₀)).det
  a : M→ℝ
  b : M→ℝ
  ψ : M→ℝ
  aDeriv : ∀ y∈H.outside,HasMFDerivAt STModel RModel a y (H.F y (H.T y))
  bDeriv : ∀ y∈H.outside,HasMFDerivAt STModel RModel b y (actualOrientedDual o H.g H.F y (H.T y))
  twistDeriv : ∀ y∈H.outside,HasMFDerivAt STModel RModel ψ y
    (actualCorrectedTwistTwo H o a b y (H.T y))
  aFlow : ∀ y∈H.outside,∀ t,a (H.flow.eval t y)=a y
  bFlow : ∀ y∈H.outside,∀ t,b (H.flow.eval t y)=b y
  twistFlow : ∀ y∈H.outside,∀ t,ψ (H.flow.eval t y)=ψ y
  radiusMaxwell : ℝ
  Mmaxwell : ℝ
  MaxwellDecay : ∀ x : SpaceModel,radiusMaxwell<‖x‖ →
    ‖a (H.selectedEnd.ι x)‖≤Mmaxwell*‖x‖^(-H.selectedEnd.exponent/2:ℝ) ∧
    ‖b (H.selectedEnd.ι x)‖≤Mmaxwell*‖x‖^(-H.selectedEnd.exponent/2:ℝ)
  radiusTwist : ℝ
  Mtwist : ℝ
  twistDecay : ∀ x : SpaceModel,radiusTwist<‖x‖ →
    ‖ψ (H.selectedEnd.ι x)‖≤Mtwist*‖x‖^(-H.selectedEnd.exponent:ℝ)

theorem actual_normalized_Ernst_potentials_from_original_input
    (H : ClassificationInput (M:=M) (S:=S)) :
    Nonempty (ActualNormalizedErnstPotentials H) := by
  obtain ⟨x₀,hx,p₀,hp,o,hOri,R,_,C,Cp,a,b,ha,hb,stat,decay⟩ :=
    actualOriginalMaxwell_normalized_from_original_input H
  obtain ⟨K,_,CK,CKp,rate⟩ := actual_original_unshifted_twist_AF_price H o
  let M := originalPotentialPrice C (H.selectedEnd.exponent/2)
  have M0 : 0≤M := by
    unfold M originalPotentialPrice
    have ep := half_pos H.selectedEnd.af.1
    exact add_nonneg (div_nonneg Cp.le ep.le)
      (div_nonneg (mul_nonneg (by norm_num) Cp.le) (Real.rpow_nonneg (by norm_num) _))
  obtain ⟨RT,_,CT,_,ψ,dψ,sψ,priceψ⟩ := actual_twist_normalizes_from_same_Killing_price H o a b ha hb
    (max (2*R) (R+1)) M M0 decay K CK CKp.le rate
  exact ⟨{
    x₀ := x₀, p₀ := p₀,far := hx,physicalPoint := hp,o := o,orientation := hOri
    a := a,b := b,ψ := ψ,aDeriv := ha,bDeriv := hb,twistDeriv := dψ
    aFlow := fun y hy t=>(stat y hy t).1, bFlow := fun y hy t=>(stat y hy t).2,twistFlow := sψ
    radiusMaxwell := max (2*R) (R+1),Mmaxwell := M,MaxwellDecay := decay
    radiusTwist := max (2*RT) (RT+1),Mtwist := originalPotentialPrice CT H.selectedEnd.exponent,
    twistDecay := priceψ }⟩

theorem ActualNormalizedErnstPotentials.local_physical_action
    {H : ClassificationInput (M:=M) (S:=S)} (Q : ActualNormalizedErnstPotentials H) (p : H.outside) :
    ∃ W : ActualAffinePhysicalBox H p,
      (∀ x∈W.dom,0<Q.o.sign p.val (W.coordinates x)*(actualChartJacobian W.coordinates x).det) ∧
      ActualOriginalRotationChart W.dom W.metric (W.originalErnst Q.a Q.b Q.ψ)
        (W.originalPhi Q.a Q.b) W.originalMaxwell (W.originalCorrected Q.a Q.b) ∧
      Nonempty (ActualBoxActionFamily W Q.a Q.b Q.ψ) := by
  obtain ⟨U⟩ := actual_make_affine_physical_box H p
  obtain ⟨W,orient⟩ := actual_orient_affine_physical_box U Q.o
  have P := W.produces_originalRotationChart Q.o orient Q.a Q.b Q.ψ Q.aDeriv Q.bDeriv Q.twistDeriv
    Q.aFlow Q.bFlow Q.twistFlow
  exact ⟨W,orient,P,W.localCanonicalPhysicalAction Q.a Q.b Q.ψ P Q.aFlow Q.bFlow⟩

#print axioms actual_normalized_Ernst_potentials_from_original_input
#print axioms ActualNormalizedErnstPotentials.local_physical_action
end
end EMClassification.Tod3.ChartCovariance

