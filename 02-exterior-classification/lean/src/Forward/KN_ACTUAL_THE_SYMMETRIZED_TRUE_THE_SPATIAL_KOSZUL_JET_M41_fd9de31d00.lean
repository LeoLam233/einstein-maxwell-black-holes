import integration_tod3.RecoveryActualOriginalRotatingMaxwellCartanZeroInArbitraryChart

/-! Coordinate Lie derivative on the original slice. The twice-lowered
connection is calculated using the same h and the same raised mixed row,
so its later comparison with the physical second fundamental form does
not introduce a separate axial Killing equation. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci PairedGeometry
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000

theorem kn_actual_the_measured_one_form_jet_pairs_twice_with_the_original_spatial_Koszul_jet
    (h:SpatialCov2) (p:SpaceModel→Tangent) (x:SpaceModel) (X:Tangent)
    (sy:∀ᶠ z in 𝓝 x,(h z).transpose=h z) (hd:IsUnit (h x).det) (low:p x=h x *ᵥ X) (i j:Ix3):
    let J:=actualRecoveryCovectorJet h p x
    let D:=fun i j k:Ix3=>normCutSpatialPartial (fun z=>h z j k) x i
    (J+J.transpose) i j=normCutSpatialPartial (fun z=>p z j) x i+normCutSpatialPartial (fun z=>p z i) x j-
      ∑k:Ix3,X k*(D i j k+D j i k-D k i j) := by
  intro J D
  have sym (a b:Ix3):h x a b=h x b a:=congrFun (congrFun sy.self_of_nhds b) a
  have dsy (a b c:Ix3):D a b c=D a c b:=by
    have near:(fun z=>h z b c)=ᶠ[𝓝 x](fun z=>h z c b):=sy.mono (fun z hz=>congrFun (congrFun hz c) b)
    exact congrArg (fun L:SpaceModel→L[ℝ]ℝ=>L (endUnitAxis a)) near.fderiv_eq
  have row (a b:Ix3): (∑l:Ix3,actualNativeSpinGamma h a x l b*p x l)=
      ∑k:Ix3,X k*((D a b k+D b a k-D k a b)/2):=by
    let Γ:=actualNativeSpinGamma h a x
    calc
      (∑l:Ix3,Γ l b*p x l)=∑l:Ix3,∑k:Ix3,X k*(h x k l*Γ l b):=by
        apply Finset.sum_congr rfl
        intro l _
        rw [low,Matrix.mulVec,dotProduct,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [sym l k]
        ring
      _=∑k:Ix3,X k*(h x*Γ) k b:=by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Matrix.mul_apply,Finset.mul_sum]
      _=∑k:Ix3,X k*((D a b k+D b a k-D k a b)/2):=by
        apply Finset.sum_congr rfl
        intro k _
        rw [show (h x*Γ) k b=(D a b k+D b a k-D k a b)/2 from actual_native_spin_Christoffel_lowers h a b k x hd]
  change (normCutSpatialPartial (fun z=>p z j) x i-∑k:Ix3,actualNativeSpinGamma h i x k j*p x k)+
    (normCutSpatialPartial (fun z=>p z i) x j-∑k:Ix3,actualNativeSpinGamma h j x k i*p x k)=_
  rw [row,row]
  have eq:(∑k:Ix3,X k*((D i j k+D j i k-D k i j)/2))+
      (∑k:Ix3,X k*((D j i k+D i j k-D k j i)/2))=∑k:Ix3,X k*(D i j k+D j i k-D k i j):=by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [dsy k j i]
    ring
  linarith only [eq]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_measured_one_form_jet_pairs_twice_with_the_original_spatial_Koszul_jet
