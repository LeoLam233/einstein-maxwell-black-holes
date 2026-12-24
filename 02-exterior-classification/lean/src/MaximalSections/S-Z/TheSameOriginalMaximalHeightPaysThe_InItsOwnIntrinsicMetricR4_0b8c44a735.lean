
import C30RTod5TheSameActualRegisteredContactRoomHasOneIntrinsicCurrentGermWithItsOriginalPhysicalFluxesR4
import C30RTod5TheSamePhysicalAccelerationDivergenceIsTheTrueTwoFieldRaychaudhuriInTheOrientedContactFrameR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic Tod3.SpinClifford
open Tod3.PairedGeometry Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

-- Keep the writes of the existing physical tensors opaque in the
-- assembly: their equality is by the exact native lemmas below,
-- not by reducing the whole original Einstein--Maxwell record.
attribute [local irreducible] chartB chartCovariantVectorSlot c30rSourceRankField
  c30rTrueRankedNormal c30rNativeHorizontalGraphColumn c30rTrueHorizontalCurvature
  c30rReadOne c30rTrueInducedHorizontalGram c30rOriginalMeasuredGraphLapse c30rTod5MeasuredContactMass

set_option diagnostics true in
/-- A genuinely maximal smooth native height in the true positive-angle
electrovacuum supplies the entire C30R pointwise contact system for
its own gap m²−N². The differentiated current comes from a genuine
germ equality, retaining the original h and all three cyclic Maxwell
divergence fields together with the original normal acceleration. -/
theorem c30rTod5_the_same_physically_maximal_original_height_pays_the_full_actual_contact_system_in_its_induced_metric
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (hs : s∈Ico (0:ℝ) 1)
    (w : SpaceModel→ℝ) (x : SpaceModel) (wd : ContDiffAt ℝ ∞ w x)
    (smoothW : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ w y)
    (hz : c30rInsideSource H p (c30rHeightPoint w x))
    (hf : c30rOriginalF H (c30rLocalGraphInSpacetime D p w x)<1)
    (hp : 0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s)
      (c30rHeightSlope w) (c30rHeightPoint w x))
    (max : ∀ᶠ y in 𝓝 x,c30rTrueSharpGraphEquation (c30rGSharpFromOriginal D Q p s) w y)
    {q : H.outside} (W : ActualAffinePhysicalBox H q) (l : SpaceTimeModel→V4)
    (F : SpaceTimeModel→SpaceTimeModel) (orient : W.c30rPositive Q) (good : W.c30rPrimitive Q s l)
    (st : ∀ i,translationInvariantOn (eAxis 0) (fun y=>l y i) W.dom)
    (fs : ContDiffAt ℝ ∞ F (c30rHeightPoint w x))
    (jac : IsUnit (actualChartJacobian F (c30rHeightPoint w x)).det)
    (time : ∀ (y : SpaceTimeModel) (t : ℝ),F (y+t • eAxis 0)=F y+t • eAxis 0)
    (phys : ∀ᶠ y in 𝓝 (c30rHeightPoint w x),
      F y∈W.dom ∧ c30rOriginalBoxRead W (F y)=c30rSourceRoom D p y)
    (C : (Matrix Ix3 Ix3 ℝ)) (c0 : IsUnit C.det) :
    let I := c30rHeightPoint w
    let z := I x
    let t := Real.arccos s
    let v := c30rReadOne F l
    let g := c30rSourceRankField D Q p s v
    let n := c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    let E₀ := c30rNativeHorizontalGraphColumn D Q p s v w z
    let e := fun i : Ix3=>∑ j,C j i • E₀ j
    let T : Ix4→SpaceTimeModel := Fin.cases (n z) e
    let J := (normFrameRows T).transpose
    let ε := c30rOrientationOfFrame (actualChartJacobian F z)
    let h := c30rTrueInducedHorizontalGram D Q p s w
    let Ω := c30rTrueHorizontalCurvature D Q p s w
    let c := c30rAxialTrueTwist (C.transpose*Ω x*C)
    let k := C.transpose*c30rLeviCivitaShape g n z E₀*C
    let X₀ := c30rGenuineHorizontalShift D Q p s w
    let X := C⁻¹ *ᵥ X₀ x
    let Z := fun y=>(h y)⁻¹ *ᵥ (Ω y *ᵥ X₀ y)
    let N := c30rOriginalMeasuredGraphLapse D Q p s w
    let m := c30rTod5MeasuredContactMass D Q p s w
    let gap := fun y=>m y^2-N y^2
    let S₁ := fun y=>writtenAngleQFirst (W.c30rU Q (F (I y))) (W.originalPhi Q.a Q.b (F (I y))) t
    let S₂ := fun y=>writtenAngleQSecond (W.c30rU Q (F (I y))) t
    let p₁ := fun y=>(S₁ y).re
    let j₁ := fun y=>(S₁ y).im
    let b₂ := fun y=>(S₂ y).im
    let r := fun y=>1-(p₁ y^2+j₁ y^2)/2
    let R₁ := actualCoordinatePull F (readRealTwo (W.c30rFirst Q l t))
    let R₂ := actualCoordinatePull F (readRealTwo (W.c30rSecond Q l t))
    let E := actualPairElectricWritten R₂ z J
    let B := actualPairMagneticWritten g R₂ z J ε
    let E₁ := actualPairElectricWritten R₁ z J
    let B₁ := actualPairMagneticWritten g R₁ z J ε
    let P := pRaw (p₁ x) (j₁ x) E₁ B₁
    let d (u : SpaceModel→ℝ) := C.transpose *ᵥ (fun i=>fderiv ℝ u x (horizontalSpatialAxis i))
    (C.transpose*h x*C=1) →
    (∀ i j,chartB g z (T i) (T j)=normDFrame i j) →
    0<ε*J.det →
    0<N x ∧ 0<m x ∧ (k,c,E₁,B₁)∈contactUnknownTracefree ∧
    sq3 X=2*m x*r x-(p₁ x^2+j₁ x^2)^2/4-b₂ x^2-gap x ∧
    m x • c=B+qRaw (p₁ x) (j₁ x) E₁ B₁ ∧
    (2*N x)⁻¹ • d gap=r x • E+(1+m x) • P+matrixAt k X+
      b₂ x • B+(N x/2-(m x)^2/N x) • cross3 X c ∧
    actualHorizontalIntrinsicDivergence h (actualHorizontalContactIntrinsicCurrent h N gap Z) x=
      -N x*contactJActual (N x) (m x) (sq3 E₁+sq3 B₁) (matrixSq k)
        (dot3 X (cross3 E₁ B₁)) c E B P := by
  intro I z t v g n E₀ e T J ε h Ω c k X₀ X Z N m gap S₁ S₂ p₁ j₁ b₂ r R₁ R₂ E B E₁ B₁ P d gram ortho oj
  let I₁ := actualCoordinatePull F (readImagTwo (W.c30rFirst Q l t))
  let I₂ := actualCoordinatePull F (readImagTwo (W.c30rSecond Q l t))
  let ρ := fun y=>ε*actualHorizontalChartDensity h y
  let Bf := c30rTod5OriginalCyclicContactRead D Q p s w v
  let U := c30rTod5ActualCyclicFluxField ρ 1 (Bf I₂)
  let U₁ := c30rTod5ActualCyclicFluxField ρ 1 (Bf I₁)
  let V₁ := c30rTod5ActualCyclicFluxField ρ (-1) (Bf R₁)
  let acc : SpaceModel→V3 := fun y i=>N y*chartCovariantVectorSlot g n (I y) (n (I y)) i.succ
  have wd₂ : ContDiffAt ℝ 2 w x := wd.of_le (by norm_num)
  have Diff := c30rTod5_the_true_original_height_and_same_two_physical_Maxwell_fields_pay_the_exact_native_gap_current_and_contact_rows
    D Q p s hs w x wd hz hf hp W l F orient good st fs jac time phys C c0 gram ortho oj
  obtain ⟨np,mp,dN,md,pd,jd,mc,dm,dp,dj,db,gradP,gradJ,gradB,_,price,len⟩:=Diff
  have reads := c30rTod5_the_same_original_native_height_pays_all_three_intrinsic_Maxwell_divergences
    D Q p s hs w x wd₂ hz hf hp W l F orient good st fs jac time phys C c0 gram ortho oj
  obtain ⟨Ueq,U₁eq,V₁eq,_,Djets,dU,dU₁,dV₁⟩:=reads
  have u (A : V3) : C⁻¹ *ᵥ (C *ᵥ A)=A := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul C c0,Matrix.one_mulVec]
  have UE : C⁻¹ *ᵥ U x=E := by
    change U x=C *ᵥ E at Ueq
    rw [Ueq,u]
  have UE₁ : C⁻¹ *ᵥ U₁ x=E₁ := by
    change U₁ x=C *ᵥ E₁ at U₁eq
    rw [U₁eq,u]
  have VB₁ : C⁻¹ *ᵥ V₁ x=B₁ := by
    change V₁ x=C *ᵥ B₁ at V₁eq
    rw [V₁eq,u]
  have divU : actualHorizontalIntrinsicDivergence h U x=dot3 c (horizontalMagneticDerivative (N x) X E B) := by
    change actualHorizontalIntrinsicDivergence h U x=dot3 c _ at dU
    rw [gradB,db] at dU
    exact dU
  have divU₁ : actualHorizontalIntrinsicDivergence h U₁ x=dot3 c (horizontalMagneticDerivative (N x) X E₁ B₁) := by
    change actualHorizontalIntrinsicDivergence h U₁ x=dot3 c _ at dU₁
    rw [gradJ,dj] at dU₁
    exact dU₁
  have divV₁ : actualHorizontalIntrinsicDivergence h V₁ x= -dot3 c (horizontalElectricDerivative (N x) X E₁ B₁) := by
    change actualHorizontalIntrinsicDivergence h V₁ x= -dot3 c _ at dV₁
    rw [gradP,dp] at dV₁
    exact dV₁
  obtain ⟨accJ,accDiv⟩:=c30rTod5_the_original_lapse_weighted_acceleration_pays_its_actual_two_field_Raychaudhuri_in_the_same_contact_frame
    D Q p s hs w x wd hz hf hp max W l F orient good st fs jac time phys C c0 gram ortho oj dN
  have evt : actualHorizontalContactIntrinsicCurrent h N gap Z=ᶠ[𝓝 x]
      (fun y i=>m y*(U y i+p₁ y*U₁ y i+j₁ y*V₁ y i)-acc y i) :=
    c30rTod5_the_actual_contact_current_is_the_germ_of_the_same_physical_cyclic_fields_and_normal_acceleration
    D Q p s hs w x wd smoothW hz hf hp W l F orient good st fs jac time phys
  have eq := c30rTod5_the_same_native_Maxwell_and_acceleration_fields_give_the_full_intrinsic_contact_current
    h x C c0 m p₁ j₁ N U U₁ V₁ acc Z X B c (matrixSq k) md pd jd
    (fun i=>(Djets i).1) (fun i=>(Djets i).2.1) (fun i=>(Djets i).2.2.1) accJ np.ne'
  dsimp only at eq
  simp only [UE,UE₁,VB₁] at eq
  have final := eq mc dm dp dj divU divU₁ divV₁ accDiv evt
  obtain ⟨_,_,_,_,ks,kt,_,_⟩:=c30rTod5_the_actual_oriented_contact_frame_keeps_the_same_native_shape_shift_and_lapse_jet
    D Q p s hs w x wd₂ hz hf hp W l F orient good st fs time phys C c0 gram
  have trace : (k,c,E₁,B₁)∈contactUnknownTracefree := by
    refine ⟨fun i j=>congrArg (fun A:(Matrix Ix3 Ix3 ℝ)=>A j i) ks,?_⟩
    have t : k.trace=0 := kt.mpr max.self_of_nhds
    simpa [Matrix.trace,Fin.sum_univ_three,add_assoc] using t
  refine ⟨np,mp,trace,len,mc.symm,?_,final⟩
  simpa only [d,actualHorizontal_axes_same_as_intrinsic] using price

#print axioms c30rTod5_the_same_physically_maximal_original_height_pays_the_full_actual_contact_system_in_its_induced_metric
end
end EMClassification.Tod4
