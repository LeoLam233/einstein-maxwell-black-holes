
import C30RTod5TheSameOriginalHeightAndTwoPhysicalFieldsGiveTheActualGapCurrentAndSharpContactRowsR9
import C30RTod5TheSameOriginalNativeHeightPaysAllThreePhysicalMaxwellDivergencesInItsActualInducedMetricR5
import C30RTod5OneTrueContactFrameUsesThePhysicalOrientationRatherThanTheCoordinateOrderingR3
import C30RSeatHorizontalOpenRegister

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic Tod3.SpinClifford
open Tod3.PairedGeometry Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- The raw cyclic readout of the genuine two-form on the exact
unflattened native graph. The original spatial lookups are the two
cyclic legs of its own rank lift. -/
def c30rTod5OriginalCyclicContactRead (D : RestActualOriginalPhysicalEndReceipt H τ)
    (Q : ActualNormalizedErnstPotentials H) (p : C30RBase H) (s : ℝ)
    (w : SpaceModel→ℝ) (v : SpaceTimeModel→V4) (B : Cov2) (y : SpaceModel) (i : Ix3) : ℝ :=
  let z := c30rHeightPoint w y
  let e := c30rNativeHorizontalGraphColumn D Q p s v w z
  chartB B z (e (horizontalCyclicFirst i)) (e (horizontalCyclicSecond i))

/-- Fix the physical orientation at the center of the actual room.
On a neighborhood it is the same sign of the true nonlinear
coordinate derivative, since that determinant is continuous and
nonzero there. No choice of a normalized screen at nearby points
can change the true signed density. -/
theorem c30rTod5_the_same_native_chart_orientation_is_fixed_on_one_true_germ
    (F : SpaceTimeModel→SpaceTimeModel) (z : SpaceTimeModel)
    (fs : ContDiffAt ℝ ∞ F z) (jac : IsUnit (actualChartJacobian F z).det) :
    (fun y=>c30rOrientationOfFrame (actualChartJacobian F y))=ᶠ[𝓝 z]
      (fun _=>c30rOrientationOfFrame (actualChartJacobian F z)) := by
  have row (i j : Ix4) :
      ContDiffAt ℝ ∞ (fun y=>actualChartJacobian F y i j) z := by
    have proj : ContDiffAt ℝ ∞ (fun y=>F y i) z :=
      (axisRead i).contDiff.contDiffAt.comp z fs
    have df : ContDiffAt ℝ ∞ (fderiv ℝ (fun y=>F y i)) z :=
      proj.fderiv_right (m:=∞) (by simp)
    change ContDiffAt ℝ ∞ (fun y=>(fderiv ℝ (fun u=>F u i) y) (eAxis j)) z
    exact df.clm_apply contDiffAt_const
  have Jsm : ContDiffAt ℝ ∞ (actualChartJacobian F) z :=
    contDiffAt_pi.mpr (fun i=>contDiffAt_pi.mpr (row i))
  have Sdet : ContDiff ℝ ∞ (fun A:(Matrix Ix4 Ix4 ℝ)=>A.det) :=
    contDiffOn_univ.mp (actualMatrix_det_contDiffOn univ id
      (fun i j=>(show ContDiff ℝ ∞ (fun A:(Matrix Ix4 Ix4 ℝ)=>A i j) from by fun_prop).contDiffOn))
  have d : ContinuousAt (fun y=>(actualChartJacobian F y).det) z :=
    (Sdet.contDiffAt.comp z Jsm).continuousAt
  by_cases pos : 0<(actualChartJacobian F z).det
  · filter_upwards [d.eventually (Ioi_mem_nhds pos)] with y yl
    simp only [c30rOrientationOfFrame,if_pos pos,if_pos yl]
  · have neg : (actualChartJacobian F z).det<0 :=
      lt_of_le_of_ne (le_of_not_gt pos) (isUnit_iff_ne_zero.mp jac)
    filter_upwards [d.eventually (Iio_mem_nhds neg)] with y yl
    simp only [c30rOrientationOfFrame,if_neg pos,if_neg (not_lt_of_ge yl.le)]

/-- The real same normal and three true horizontal lifts supply an
oriented normalized basis, with no frame, tetrad, or orientation
value beyond the orientation of the actual coordinate change. -/
theorem c30rTod5_every_true_native_height_point_supplies_an_oriented_contact_frame
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (hs : s∈Icc (0:ℝ) 1)
    (w : SpaceModel→ℝ) (x : SpaceModel) (wd : DifferentiableAt ℝ w x)
    (hz : c30rInsideSource H p (c30rHeightPoint w x))
    (hf : c30rOriginalF H (c30rLocalGraphInSpacetime D p w x)<1)
    (hp : 0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s)
      (c30rHeightSlope w) (c30rHeightPoint w x))
    (v : SpaceTimeModel→V4)
    (v0 : v (c30rHeightPoint w x) 0=1-c30rOriginalActiveD D Q p s (c30rHeightPoint w x))
    (ε : ℝ) (eps : ε=1 ∨ ε= -1) :
    let z := c30rHeightPoint w x
    let g := c30rSourceRankField D Q p s v
    let n := c30rTrueRankedNormal D Q p s v (c30rHeightSlope w) z
    let h := c30rTrueInducedHorizontalGram D Q p s w x
    let E := c30rNativeHorizontalGraphColumn D Q p s v w z
    ∃ C : (Matrix Ix3 Ix3 ℝ),IsUnit C.det ∧ C.transpose*h*C=1 ∧
      let T : Ix4→SpaceTimeModel:=Fin.cases n (fun i=>∑ j,C j i • E j)
      (∀ i j,chartB g z (T i) (T j)=normDFrame i j) ∧
      0<ε*(normFrameRows T).transpose.det := by
  intro z g n h E
  let C₀ := (actualSpinCoframe h)⁻¹
  obtain ⟨_,Cd,_,Cg⟩ := c30rPhysicalPositiveHorizontalGramMakesItsOwnFrame D Q p s hs w x wd hz hf hp
  have inv : IsUnit C₀.det := by
    change IsUnit ((actualSpinCoframe h)⁻¹).det
    rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact (isUnit_iff_ne_zero.mpr Cd.ne').inv
  let T₀ : Ix4→SpaceTimeModel := Fin.cases n (fun i=>∑ j,C₀ j i • E j)
  have basis : ∀ i j,chartB g z (T₀ i) (T₀ j)=normDFrame i j :=
    (c30rPhysicalNativeFourColumnsAreAnOrthonormalFrame D Q p s hs v w x wd hz hf v0 hp).2
  let C := C₀*Matrix.diagonal (c30rTod5ScreenCorrection ε ((normFrameRows T₀).transpose))
  obtain ⟨cu,cg,_,co,cε,_⟩:=c30rTod5_same_normal_and_three_screen_legs_can_be_oriented_by_one_physical_chart_sign
    g z n E h C₀ ε eps inv Cg basis
  exact ⟨C,cu,cg,co,cε⟩

private theorem c30rTod5_the_physically_normalized_charged_current_writes_its_three_native_vectors
    (C : (Matrix Ix3 Ix3 ℝ)) (E E₁ B₁ : V3) (p j : ℝ) :
    C *ᵥ (E+pRaw p j E₁ B₁) =
      fun i=>(C *ᵥ E) i+p*(C *ᵥ E₁) i+j*(C *ᵥ B₁) i := by
  change C *ᵥ (E+(p • E₁+j • B₁))=_
  rw [Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul]
  funext i
  change (C *ᵥ E) i+(p*(C *ᵥ E₁) i+j*(C *ᵥ B₁) i)=_
  ring

attribute [local irreducible] chartB chartCovariantVectorSlot c30rSourceRankField
  c30rTrueRankedNormal c30rNativeHorizontalGraphColumn c30rTrueHorizontalCurvature

/-- The pointwise intrinsic gap current in the true physical contact
ledger is the same field on a full neighborhood as the original
cyclic Maxwell current minus the actual lapse-weighted acceleration.
A different orthonormal screen may be chosen at each point, because
the equality uses the literal three native vectors and the same
signed density. It does not differentiate a chosen frame field. -/
theorem c30rTod5_the_actual_contact_current_is_the_germ_of_the_same_physical_cyclic_fields_and_normal_acceleration
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (hs : s∈Ico (0:ℝ) 1)
    (w : SpaceModel→ℝ) (x : SpaceModel) (wd : ContDiffAt ℝ ∞ w x)
    (smoothW : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ w y)
    (hz : c30rInsideSource H p (c30rHeightPoint w x))
    (hf : c30rOriginalF H (c30rLocalGraphInSpacetime D p w x)<1)
    (hp : 0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s)
      (c30rHeightSlope w) (c30rHeightPoint w x))
    {q : H.outside} (W : ActualAffinePhysicalBox H q) (l : SpaceTimeModel→V4)
    (F : SpaceTimeModel→SpaceTimeModel) (orient : W.c30rPositive Q) (good : W.c30rPrimitive Q s l)
    (st : ∀ i,translationInvariantOn (eAxis 0) (fun y=>l y i) W.dom)
    (fs : ContDiffAt ℝ ∞ F (c30rHeightPoint w x))
    (jac : IsUnit (actualChartJacobian F (c30rHeightPoint w x)).det)
    (time : ∀ (y : SpaceTimeModel) (t : ℝ),F (y+t • eAxis 0)=F y+t • eAxis 0)
    (phys : ∀ᶠ y in 𝓝 (c30rHeightPoint w x),
      F y∈W.dom ∧ c30rOriginalBoxRead W (F y)=c30rSourceRoom D p y) :
    let I := c30rHeightPoint w
    let t := Real.arccos s
    let v := c30rReadOne F l
    let g := c30rSourceRankField D Q p s v
    let n := c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    let ε := c30rOrientationOfFrame (actualChartJacobian F (I x))
    let h := c30rTrueInducedHorizontalGram D Q p s w
    let Ω := c30rTrueHorizontalCurvature D Q p s w
    let X := c30rGenuineHorizontalShift D Q p s w
    let Z := fun y=>(h y)⁻¹ *ᵥ (Ω y *ᵥ X y)
    let N := c30rOriginalMeasuredGraphLapse D Q p s w
    let m := c30rTod5MeasuredContactMass D Q p s w
    let q := fun y=>m y^2-N y^2
    let S₁ := fun y=>writtenAngleQFirst (W.c30rU Q (F (I y))) (W.originalPhi Q.a Q.b (F (I y))) t
    let p₁ := fun y=>(S₁ y).re
    let j₁ := fun y=>(S₁ y).im
    let R₁ := actualCoordinatePull F (readRealTwo (W.c30rFirst Q l t))
    let I₁ := actualCoordinatePull F (readImagTwo (W.c30rFirst Q l t))
    let I₂ := actualCoordinatePull F (readImagTwo (W.c30rSecond Q l t))
    let ρ := fun y=>ε*actualHorizontalChartDensity h y
    let B := c30rTod5OriginalCyclicContactRead D Q p s w v
    let E := c30rTod5ActualCyclicFluxField ρ 1 (B I₂)
    let E₁ := c30rTod5ActualCyclicFluxField ρ 1 (B I₁)
    let B₁ := c30rTod5ActualCyclicFluxField ρ (-1) (B R₁)
    let V := fun y i=>N y*chartCovariantVectorSlot g n (I y) (n (I y)) i.succ
    actualHorizontalContactIntrinsicCurrent h N q Z=ᶠ[𝓝 x]
      (fun y i=>m y*(E y i+p₁ y*E₁ y i+j₁ y*B₁ y i)-V y i) := by
  intro I t v g n ε h Ω X Z N m qgap S₁ p₁ j₁ R₁ I₁ I₂ ρ B E E₁ B₁ V
  let z := I x
  let G := c30rGSharpFromOriginal D Q p s
  let slope := c30rHeightSlope w
  have sc : s∈Icc (0:ℝ) 1 := ⟨hs.1,hs.2.le⟩
  have wd₂ : ContDiffAt ℝ 2 w x := wd.of_le (by norm_num)
  have wd₁ : DifferentiableAt ℝ w x := wd₂.differentiableAt (by norm_num)
  have dI : DifferentiableAt ℝ I x :=
    actualAxisRepack.symm.toContinuousLinearMap.differentiableAt.comp x (wd₁.prodMk differentiableAt_id)
  have dG := (c30rRealParameterFderivFormula D Q p z hz hf s sc).1
  have gJ : MetricJetAt G z := fun i j=>differentiableAt_pi.mp (differentiableAt_pi.mp dG i) j
  have dd : DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z) :=
    (show c30rSpatialProjection z=x from c30rHeightPoint_spatial w x).symm ▸
      (wd₂.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have pf : DifferentiableAt ℝ slope z := (c30rPhysicalHeightHessianJet w z dd).1
  have pr := (c30rTrueSharpGraphPressureContinuousAt G slope z gJ pf hp).eventually (Ioi_mem_nhds hp)
  obtain ⟨Room,op,mz,fsR,inW,reg,read⟩:=c30rActualRereadingHasOpenSmoothJacobianRoom D p z hz W F fs jac phys
  have onR : ∀ᶠ y in 𝓝 z,y∈Room := op.mem_nhds mz
  have Eps := c30rTod5_the_same_native_chart_orientation_is_fixed_on_one_true_germ F z fs jac
  have nh : ∀ᶠ y in 𝓝 z,c30rInsideSource H p y ∧ c30rOriginalF H (c30rSourceRoom D p y)<1 ∧
      0<stationaryGraphPressure G slope y ∧ y∈Room ∧
      c30rOrientationOfFrame (actualChartJacobian F y)=ε := by
    filter_upwards [c30rWholeOriginalChamberNear D Q p z hz hf,pr,onR,Eps] with y h a b c
    exact ⟨h.1,h.2,a,b,c⟩
  have ws : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ w y := smoothW
  filter_upwards [dI.continuousAt.tendsto.eventually nh,ws] with y hy wy
  let zy := I y
  have yp : zy∈Room := hy.2.2.2.1
  have fy : ContDiffAt ℝ ∞ F zy := (fsR zy yp).contDiffAt (op.mem_nhds yp)
  have jac_y := reg zy yp
  have onRz : ∀ᶠ u in 𝓝 zy, u∈Room := op.mem_nhds yp
  have py : ∀ᶠ u in 𝓝 zy,F u∈W.dom ∧ c30rOriginalBoxRead W (F u)=c30rSourceRoom D p u :=
    onRz.mono (fun u hu=>⟨inW hu,read u hu⟩)
  have εy : c30rOrientationOfFrame (actualChartJacobian F zy)=ε := hy.2.2.2.2
  have eps : ε=1 ∨ ε= -1 := by
    unfold ε c30rOrientationOfFrame
    split <;> simp
  have wy₂ : ContDiffAt ℝ 2 w y := wy.of_le (by norm_num)
  obtain ⟨norm,_,_⟩:=c30rPhysicalSourceGaugeSuppliesItsOwnJets D Q p s zy W l good st F fy time py
  obtain ⟨C,c0,gram,ortho,oj⟩:=c30rTod5_every_true_native_height_point_supplies_an_oriented_contact_frame
    D Q p s sc w y (wy₂.differentiableAt (by norm_num)) hy.1 hy.2.1 hy.2.2.1 v norm.self_of_nhds ε eps
  have fields := c30rTod5_the_same_original_native_height_pays_all_three_intrinsic_Maxwell_divergences
    D Q p s hs w y wy₂ hy.1 hy.2.1 hy.2.2.1 W l F orient good st fy jac_y time py C c0
  have price := c30rTod5_the_true_original_height_and_same_two_physical_Maxwell_fields_pay_the_exact_native_gap_current_and_contact_rows
    D Q p s hs w y wy hy.1 hy.2.1 hy.2.2.1 W l F orient good st fy jac_y time py C c0
  have E' : 0<c30rOrientationOfFrame (actualChartJacobian F zy)*
      (normFrameRows (Fin.cases ((n zy)) (fun i : Ix3=>∑ j,C j i •
        c30rNativeHorizontalGraphColumn D Q p s v w zy j))).transpose.det := by
    rw [εy]
    exact oj
  dsimp only at fields price
  obtain ⟨e₂,e₁,b₁,_,_,_,_,_⟩:=fields gram ortho E'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,current,_,_⟩:=price gram ortho E'
  let T : Ix4→SpaceTimeModel := Fin.cases (n zy) (fun i : Ix3=>
    ∑ j,C j i • c30rNativeHorizontalGraphColumn D Q p s v w zy j)
  let J := (normFrameRows T).transpose
  let R₂ := actualCoordinatePull F (readRealTwo (W.c30rSecond Q l t))
  let e₂' := actualPairElectricWritten R₂ zy J
  let e₁' := actualPairElectricWritten R₁ zy J
  let b₁' := actualPairMagneticWritten g R₁ zy J ε
  rw [εy] at e₂ e₁ b₁ current
  change E y=C *ᵥ e₂' at e₂
  change E₁ y=C *ᵥ e₁' at e₁
  change B₁ y=C *ᵥ b₁' at b₁
  let a : V3 := fun i=>chartCovariantVectorSlot g n zy (n zy) i.succ
  change actualHorizontalContactIntrinsicCurrent h N qgap Z y=
    m y • (C *ᵥ (e₂'+pRaw (p₁ y) (j₁ y) e₁' b₁'))-N y • a at current
  rw [current,c30rTod5_the_physically_normalized_charged_current_writes_its_three_native_vectors,←e₂,←e₁,←b₁]
  rfl

#print axioms c30rTod5_the_same_native_chart_orientation_is_fixed_on_one_true_germ
#print axioms c30rTod5_every_true_native_height_point_supplies_an_oriented_contact_frame
#print axioms c30rTod5_the_actual_contact_current_is_the_germ_of_the_same_physical_cyclic_fields_and_normal_acceleration
end
end EMClassification.Tod4
