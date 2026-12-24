import integration_tod3.SpinActualNativeDiracMetricGerm
import integration_tod3.SpinActualNativeArbitraryPairedSubtraction

/-! Curvature, covariant spin gradients, and the original
regularized current depend only on the actual local germs.
A smooth extension across an artificial chart edge is not an
extension of the physical fields on the original manifold. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Tod4 SpinRegularization
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem actual_native_spatial_connection_on_same_germ
    {h g : SpatialCov2} {x : SpaceModel} (H : h=ᶠ[𝓝 x] g) (U V : SpaceModel) :
    normCutIntrinsicGamma h x U V=normCutIntrinsicGamma g x U V := by
  have D (w : SpaceModel) : endMatrixDiff h x w=endMatrixDiff g x w := by
    ext i j
    have E : (fun y=>h y i j)=ᶠ[𝓝 x](fun y=>g y i j) :=
      H.mono (fun _ q=>congrFun (congrFun q i) j)
    exact congrArg (fun l : SpaceModel→L[ℝ]ℝ=>l w) E.fderiv_eq
  have E : normCutKoszulCov h x U V=normCutKoszulCov g x U V := by
    funext i
    simp only [normCutKoszulCov,D]
  unfold normCutIntrinsicGamma
  rw [H.self_of_nhds,E]

theorem actual_native_scalar_curvature_on_same_germ
    {h g : SpatialCov2} {x : SpaceModel} (H : h=ᶠ[𝓝 x] g) :
    actualNativeFullScalarCurvature h x=actualNativeFullScalarCurvature g x := by
  have E (U V : SpaceModel) :
      (fun y=>normCutIntrinsicGamma h y U V)=ᶠ[𝓝 x](fun y=>normCutIntrinsicGamma g y U V) :=
    (eventually_eventually_nhds.2 H).mono (fun _ q=>actual_native_spatial_connection_on_same_germ q U V)
  have R (U V W : SpaceModel) :
      normCutIntrinsicR (normCutIntrinsicGamma h) x U V W=
      normCutIntrinsicR (normCutIntrinsicGamma g) x U V W := by
    unfold normCutIntrinsicR
    rw [(E V W).fderiv_eq,(E U W).fderiv_eq]
    simp only [actual_native_spatial_connection_on_same_germ H]
  unfold actualNativeFullScalarCurvature actualNativeOriginalRiemannMatrix
  simp only [R,H.self_of_nhds]

theorem actual_native_intrinsic_divergence_on_same_germ
    {h g : SpatialCov2} {J K : SpaceModel→Tangent} {x : SpaceModel}
    (H : h=ᶠ[𝓝 x] g) (V : J=ᶠ[𝓝 x] K) :
    actualHorizontalIntrinsicDivergence h J x=actualHorizontalIntrinsicDivergence g K x := by
  have D (i : Ix3) : normCutSpatialPartial (fun y=>J y i) x i=
      normCutSpatialPartial (fun y=>K y i) x i := by
    have E : (fun y=>J y i)=ᶠ[𝓝 x](fun y=>K y i) := V.mono (fun _ e=>congrFun e i)
    exact congrArg (fun l : SpaceModel→L[ℝ]ℝ=>l (endUnitAxis i)) E.fderiv_eq
  unfold actualHorizontalIntrinsicDivergence
  simp only [D,actual_native_spatial_connection_on_same_germ H,V.self_of_nhds]

theorem actual_native_spin_energy_data_on_same_germ
    {h g : SpatialCov2} {z w : SpaceModel→Spin} {τ υ : SpaceModel→ℝ} {x : SpaceModel}
    (H : h=ᶠ[𝓝 x] g) (Z : z=ᶠ[𝓝 x] w) (T : τ=ᶠ[𝓝 x] υ) :
    let f := actualNativeRegSpinF z τ
    let l := actualNativeRegSpinF w υ
    f x=l x ∧ actualNativeFrameD h f x=actualNativeFrameD g l x ∧
      actualNativeFrameSpinEnergyCost h z τ x=actualNativeFrameSpinEnergyCost g w υ x ∧
      actualNativeFrameSpinEnergySource h z τ x=actualNativeFrameSpinEnergySource g w υ x ∧
      actualHorizontalIntrinsicDivergence h (actualNativeSpinEnergyCurrent h z τ) x=
        actualHorizontalIntrinsicDivergence g (actualNativeSpinEnergyCurrent g w υ) x := by
  intro f l
  have eq (u v : SpaceModel→ℝ) (E : u=ᶠ[𝓝 x] v) (i j : Ix3) :
      normCutSpatialPartial u x i=normCutSpatialPartial v x i := by
    clear j
    exact congrArg (fun m : SpaceModel→L[ℝ]ℝ=>m (endUnitAxis i)) E.fderiv_eq
  have F : f=ᶠ[𝓝 x] l := by
    filter_upwards [Z,T] with y a b
    simp only [f,l,actualNativeRegSpinF,a,b]
  have C (u v : SpaceModel→ℝ) (E : u=ᶠ[𝓝 x] v) :
      actualNativeFrameD h u x=actualNativeFrameD g v x := by
    unfold actualNativeFrameD actualNativeFrameCovector
    rw [H.self_of_nhds,show (fun j=>normCutSpatialPartial u x j)=(fun j=>normCutSpatialPartial v x j)
      from funext (fun j=>eq _ _ E j j)]
  have Θ : actualNativeFrameTheta h z τ x=actualNativeFrameTheta g w υ x := by
    change actualNativeFrameD h (fun y=>Real.log (f y)) x=
      actualNativeFrameD g (fun y=>Real.log (l y)) x
    exact C _ _ (F.mono (fun y hi=>congrArg Real.log hi))
  have P {u v : SpaceModel→Spin} {y : SpaceModel} (J : u=ᶠ[𝓝 y] v) (i : Ix3) :
      actualNativeSpinPartial i u y=actualNativeSpinPartial i v y := by
    funext a
    have Q : (fun b=>u b a)=ᶠ[𝓝 y](fun b=>v b a) := J.mono (fun _ e=>congrFun e a)
    unfold actualNativeSpinPartial
    rw [Q.fderiv_eq]
  have G (i : Ix3) : actualNativeSpinFrameGamma h x i=actualNativeSpinFrameGamma g x i := by
    unfold actualNativeSpinFrameGamma actualNativeSpinConnection
    rw [H.self_of_nhds,actual_native_spin_Gamma_metric_germ H i,
      actual_native_spin_PartialMatrix_germ (H.mono (fun y hy=>congrArg actualSpinCoframe hy)) i]
  have S : actualNativeOrthoSpinFirst h z x=actualNativeOrthoSpinFirst g w x := by
    funext a
    unfold actualNativeOrthoSpinFirst actualNativeSpinCov
    simp only [H.self_of_nhds,P Z,G,Z.self_of_nhds]
  have D {h' g' : SpatialCov2} {z' w' : SpaceModel→Spin} {y : SpaceModel}
      (A : h'=ᶠ[𝓝 y] g') (B : z'=ᶠ[𝓝 y] w') :
      actualNativeCovariantDirac h' z' y=actualNativeCovariantDirac g' w' y := by
    rw [actual_native_spin_Dirac_metric_germ A z']
    unfold actualNativeCovariantDirac
    simp only [P B,B.self_of_nhds]
  have a0 : actualNativeRegSpinA z τ x=actualNativeRegSpinA w υ x := by
    change 1/(f x)^2=1/(l x)^2
    rw [F.self_of_nhds]
  refine ⟨F.self_of_nhds,C _ _ F,?_,?_,?_⟩
  · unfold actualNativeFrameSpinEnergyCost
    rw [a0,Θ,C τ υ T,S,Z.self_of_nhds,T.self_of_nhds]
  · unfold actualNativeFrameSpinEnergySource
    rw [a0,C τ υ T,D H Z,actual_native_scalar_curvature_on_same_germ H,T.self_of_nhds]
  · apply actual_native_intrinsic_divergence_on_same_germ H
    filter_upwards [eventually_eventually_nhds.2 H,eventually_eventually_nhds.2 Z,
      eventually_eventually_nhds.2 T] with y h z' t'
    have U : (fun q=>sqSpin (z q))=ᶠ[𝓝 y](fun q=>sqSpin (w q)) :=
      z'.mono (fun _ j=>congrArg sqSpin j)
    have dU (i : Ix3) : normCutSpatialPartial (fun q=>sqSpin (z q)) y i=
        normCutSpatialPartial (fun q=>sqSpin (w q)) y i :=
      congrArg (fun m : SpaceModel→L[ℝ]ℝ=>m (endUnitAxis i)) U.fderiv_eq
    have ag : actualNativeRegSpinA z τ y=actualNativeRegSpinA w υ y := by
      simp only [actualNativeRegSpinA,actualNativeRegSpinF,z'.self_of_nhds,t'.self_of_nhds]
    unfold actualNativeSpinEnergyCurrent actualNativeSpinEnergyW
      actualNativeSpinGradU actualNativeSpinB actualNativeSpinFrameRow
    simp only [ag,h.self_of_nhds,dU,D h z',z'.self_of_nhds]

#print axioms actual_native_scalar_curvature_on_same_germ
#print axioms actual_native_intrinsic_divergence_on_same_germ
#print axioms actual_native_spin_energy_data_on_same_germ
end
end EMClassification.Tod3.SpinClifford