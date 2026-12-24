
import C30RTod5TheTrueNativeContactCoframeCanBeChosenSmoothlyWithTheOnePhysicalOrientationR3
import C30RTod5TheOriginalIntrinsicContactMaximumPrincipleCanBeCenteredAtAnyTrueNativePointR3
import C30RTod5TheSameOriginalMaximalHeightPaysTheFullPhysicalContactEquationInItsOwnIntrinsicMetricR4
import C30RSeatHorizontalElectrovacDivergence

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic Tod3.SpinClifford
open Tod3.PairedGeometry Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

attribute [local irreducible] chartB chartCovariantVectorSlot c30rSourceRankField
  c30rTrueRankedNormal c30rNativeHorizontalGraphColumn c30rTrueHorizontalCurvature
  c30rReadOne c30rTrueInducedHorizontalGram c30rOriginalMeasuredGraphLapse c30rTod5MeasuredContactMass

set_option diagnostics true in
/-- C30R's interior first-contact principle on the original height:
at a regular positive-angle horizontally maximal graph, a
nonnegative measured m²−N² with a zero at a true interior point
vanishes on a neighborhood. All other inputs of the contact
principle are supplied from the real stationary Einstein--Maxwell
room of the same height. This is not a trace or energy hypothesis
on the transformed endpoint s=0, and uses no property of the
separate original s=1 maximal section. -/
theorem c30rTod5_a_zero_of_the_nonnegative_true_contact_gap_on_the_same_positive_angle_maximal_graph_is_open
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (hs : s∈Ico (0:ℝ) 1)
    (w : SpaceModel→ℝ) (x : SpaceModel) (wd : ContDiffAt ℝ ∞ w x)
    (smoothW : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ w y)
    (hz : c30rInsideSource H p (c30rHeightPoint w x))
    (hf : c30rOriginalF H (c30rLocalGraphInSpacetime D p w x)<1)
    (hp : 0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s)
      (c30rHeightSlope w) (c30rHeightPoint w x))
    (max : ∀ᶠ y in 𝓝 x,c30rTrueSharpGraphEquation (c30rGSharpFromOriginal D Q p s) w y) :
    let m := c30rTod5MeasuredContactMass D Q p s w
    let N := c30rOriginalMeasuredGraphLapse D Q p s w
    let gap := fun y=>m y^2-N y^2
    (∀ᶠ y in 𝓝 x,0≤gap y) → gap x=0 → gap=ᶠ[𝓝 x](fun _=>0) := by
  intro m N gap nonneg zero
  let I := c30rHeightPoint w
  let z := I x
  let G := c30rGSharpFromOriginal D Q p s
  let slope := c30rHeightSlope w
  let t := Real.arccos s
  let a := Real.sqrt (1-s^2)
  have sc : s∈Icc (0:ℝ) 1 := ⟨hs.1,hs.2.le⟩
  have a0 : 0<a := Real.sqrt_pos.mpr (by
    nlinarith only [mul_pos (sub_pos.mpr hs.2) (show 0<1+s by linarith only [hs.1])])
  have wd₂ : ContDiffAt ℝ 2 w x := wd.of_le (by norm_num)
  have iS : ContDiffAt ℝ ∞ I x :=
    actualAxisRepack.symm.contDiff.contDiffAt.comp x (wd.prodMk contDiffAt_id)
  have dd : DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z) :=
    (show c30rSpatialProjection z=x from c30rHeightPoint_spatial w x).symm ▸
      (wd₂.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  obtain ⟨q,W,l,F,orient,good,st,_,fs,time,phys,jac,_,_⟩:=
    c30rOneActualElectrovacRoomPaysDivergence D Q p s sc w z hz hf dd hp
  let v := c30rReadOne F l
  let A := c30rSourceRankField D Q p s v
  let n := c30rTrueRankedNormal D Q p s v slope
  let E₀ := fun y=>c30rNativeHorizontalGraphColumn D Q p s v w (I y)
  let h := c30rTrueInducedHorizontalGram D Q p s w
  let Ω := c30rTrueHorizontalCurvature D Q p s w
  let X₀ := c30rGenuineHorizontalShift D Q p s w
  let Z := fun y=>(h y)⁻¹ *ᵥ (Ω y *ᵥ X₀ y)
  let ε := c30rOrientationOfFrame (actualChartJacobian F z)
  have eps : ε=1 ∨ ε= -1 := by unfold ε c30rOrientationOfFrame; split <;> simp
  obtain ⟨V,Vo,Vz,VF,Vmap,Vdet,Vread⟩:=c30rActualRereadingHasOpenSmoothJacobianRoom D p z hz W F fs jac phys
  have Jd : MetricJetAt G z := by
    have df := (c30rRealParameterFderivFormula D Q p z hz hf s sc).1
    exact fun i j=>differentiableAt_pi.mp (differentiableAt_pi.mp df i) j
  have fd : DifferentiableAt ℝ slope z := (c30rPhysicalHeightHessianJet w z dd).1
  have Pn : ∀ᶠ u in 𝓝 z,0<stationaryGraphPressure G slope u :=
    (c30rTrueSharpGraphPressureContinuousAt G slope z Jd fd hp).eventually (Ioi_mem_nhds hp)
  have oc := c30rTod5_the_same_native_chart_orientation_is_fixed_on_one_true_germ F z fs jac
  have near : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ w y ∧ c30rInsideSource H p (I y) ∧
      c30rOriginalF H (c30rSourceRoom D p (I y))<1 ∧ 0<stationaryGraphPressure G slope (I y) ∧
      I y∈V ∧ c30rOrientationOfFrame (actualChartJacobian F (I y))=ε ∧
      (∀ᶠ u in 𝓝 y,c30rTrueSharpGraphEquation G w u) ∧ 0≤gap y := by
    have tr := iS.continuousAt.tendsto
    have xV := tr.eventually (Vo.mem_nhds Vz)
    have qCone := tr.eventually (c30rWholeOriginalChamberNear D Q p z hz hf)
    filter_upwards [smoothW,qCone,tr.eventually Pn,xV,tr.eventually oc,
      eventually_eventually_nhds.mpr max,nonneg] with y ws C pr hv oe eq nn
    exact ⟨ws,C.1,C.2,pr,hv,oe,eq,nn⟩
  obtain ⟨R,hr,room⟩:=Metric.mem_nhds_iff.mp near
  let U := ball x R
  have xU : x∈U := mem_ball_self hr
  have wU : ContDiffOn ℝ ∞ w U := fun y hy=>(room hy).1.contDiffWithinAt
  have wGerm (y : SpaceModel) (hy : y∈U) : ∀ᶠ u in 𝓝 y,ContDiffAt ℝ ∞ w u := by
    filter_upwards [isOpen_ball.mem_nhds hy] with u hu
    exact (wU u hu).contDiffAt (isOpen_ball.mem_nhds hu)
  have gU (y : SpaceModel) (hy : y∈U) : c30rInsideSource H p (I y) ∧
      c30rOriginalF H (c30rLocalGraphInSpacetime D p w y)<1 ∧
      0<stationaryGraphPressure G slope (I y) :=
    ⟨(room hy).2.1,(room hy).2.2.1,(room hy).2.2.2.1⟩
  have vU (y : SpaceModel) (hy : y∈U) : I y∈V := (room hy).2.2.2.2.1
  have fU (y : SpaceModel) (hy : y∈U) : ContDiffAt ℝ ∞ F (I y) :=
    (VF _ (vU y hy)).contDiffAt (Vo.mem_nhds (vU y hy))
  have fP (y : SpaceModel) (hy : y∈U) : ∀ᶠ u in 𝓝 (I y),
      F u∈W.dom ∧ c30rOriginalBoxRead W (F u)=c30rSourceRoom D p u :=
    (Vo.eventually_mem (vU y hy)).mono (fun u hu=>⟨Vmap hu,Vread u hu⟩)
  have fε (y : SpaceModel) (hy : y∈U) : c30rOrientationOfFrame (actualChartJacobian F (I y))=ε :=
    (room hy).2.2.2.2.2.1
  have tru (y : SpaceModel) (hy : y∈U) := c30rTod5_the_same_native_height_pays_all_smooth_intrinsic_contact_coefficients
    D Q p s hs w y (room hy).1 (gU y hy).1 (gU y hy).2.1 (gU y hy).2.2
    W l F orient good st (fU y hy) (Vdet _ (vU y hy)) time (fP y hy)
  let Flip : (Matrix Ix3 Ix3 ℝ) := Matrix.diagonal (fun i=>if i=0 then ε else 1)
  let C : SpaceModel→(Matrix Ix3 Ix3 ℝ) := fun y=>(actualSpinCoframe (h y))⁻¹*Flip
  let T : SpaceModel→Ix4→SpaceTimeModel := fun y i=>
    Fin.cases (n (I y)) (fun i : Ix3=>∑ j,C y j i • E₀ y j) i
  let J : SpaceModel→Matrix Ix4 Ix4 ℝ := fun y=>(normFrameRows (T y)).transpose
  obtain ⟨basis,_,sC⟩:=c30rTod5_one_fixed_physical_orientation_corrects_the_smooth_native_contact_coframe_on_the_whole_true_room
    D Q p s hs w W l F orient good st time U isOpen_ball wU gU fU
      (fun y hy=>Vdet (I y) (vU y hy)) fP ε eps
  let q₁ := fun y=>writtenAngleQFirst (W.c30rU Q (F (I y))) (W.originalPhi Q.a Q.b (F (I y))) t
  let q₂ := fun y=>writtenAngleQSecond (W.c30rU Q (F (I y))) t
  let p₁ := fun y=>(q₁ y).re
  let j₁ := fun y=>(q₁ y).im
  let b₂ := fun y=>(q₂ y).im
  let r := fun y=>1-(p₁ y^2+j₁ y^2)/2
  let R₁ := actualCoordinatePull F (readRealTwo (W.c30rFirst Q l t))
  let R₂ := actualCoordinatePull F (readRealTwo (W.c30rSecond Q l t))
  let E := fun y=>actualPairElectricWritten R₂ (I y) (J y)
  let B := fun y=>actualPairMagneticWritten A R₂ (I y) (J y) ε
  let E₁ := fun y=>actualPairElectricWritten R₁ (I y) (J y)
  let B₁ := fun y=>actualPairMagneticWritten A R₁ (I y) (J y) ε
  let K := fun y=>(C y).transpose*c30rLeviCivitaShape A n (I y) (E₀ y)*C y
  let c := fun y=>c30rAxialTrueTwist ((C y).transpose*Ω y*C y)
  let X := fun y=>(C y)⁻¹ *ᵥ X₀ y
  let dg := fun y=>(C y).transpose *ᵥ (fun i=>fderiv ℝ gap y (horizontalSpatialAxis i))
  have cb (y : SpaceModel) (hy : y∈U) : 0<N y ∧ 0<m y ∧
      (K y,c y,E₁ y,B₁ y)∈contactUnknownTracefree ∧
      sq3 (X y)=2*m y*r y-(p₁ y^2+j₁ y^2)^2/4-b₂ y^2-gap y ∧
      m y • c y=B y+qRaw (p₁ y) (j₁ y) (E₁ y) (B₁ y) ∧
      (2*N y)⁻¹ • dg y=r y • E y+(1+m y) • pRaw (p₁ y) (j₁ y) (E₁ y) (B₁ y)+
        matrixAt (K y) (X y)+b₂ y • B y+
        (N y/2-(m y)^2/N y) • cross3 (X y) (c y) ∧
      actualHorizontalIntrinsicDivergence h (actualHorizontalContactIntrinsicCurrent h N gap Z) y=
        -N y*contactJActual (N y) (m y) (sq3 (E₁ y)+sq3 (B₁ y)) (matrixSq (K y))
          (dot3 (X y) (cross3 (E₁ y) (B₁ y))) (c y) (E y) (B y)
          (pRaw (p₁ y) (j₁ y) (E₁ y) (B₁ y)) := by
    obtain ⟨unit,gram,ortho,sgn⟩:=basis y hy
    have ours:=c30rTod5_the_same_physically_maximal_original_height_pays_the_full_actual_contact_system_in_its_induced_metric
      D Q p s hs w y (room hy).1 (wGerm y hy) (gU y hy).1 (gU y hy).2.1 (gU y hy).2.2
      (room hy).2.2.2.2.2.2.1 W l F orient good st (fU y hy) (Vdet _ (vU y hy))
      time (fP y hy) (C y) unit
    have hε : 0<c30rOrientationOfFrame (actualChartJacobian F (I y))*(J y).det := by
      rw [fε y hy]
      exact sgn
    have e := ours gram ortho hε
    dsimp only at e
    rw [fε y hy] at e
    exact e
  have hh (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>h y i j) U :=
    fun y hy=>((tru y hy).1 i j).contDiffWithinAt
  have hS (y : SpaceModel) (hy : y∈U) : (h y).transpose=h y :=
    c30rTrueHorizontalGramSymmetric D Q p s w y
  have hDet (y : SpaceModel) (hy : y∈U) : 0<(h y).det :=
    (c30rTruePhysicalHorizontalVolumeOnActualGraph D Q p s sc w y
      ((room hy).1.differentiableAt (by simp)) (gU y hy).1 (gU y hy).2.1 (gU y hy).2.2).1
  have nU : ContDiffOn ℝ ∞ N U := fun y hy=>(tru y hy).2.1.contDiffWithinAt
  have mU : ContDiffOn ℝ ∞ m U := fun y hy=>(tru y hy).2.2.1.contDiffWithinAt
  have zU (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>Z y i) U :=
    fun y hy=>((tru y hy).2.2.2.2.2 i).contDiffWithinAt
  have Hx := cb x xU
  have Nm : ContinuousAt N x := (tru x xU).2.1.continuousAt
  have Mm : ContinuousAt m x := (tru x xU).2.2.1.continuousAt
  have Xm : ContinuousAt X x := by
    apply continuousAt_pi.mpr
    intro i
    simp only [X,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    have piece (j : Ix3) : ContinuousAt (fun y=>(C y)⁻¹ i j*X₀ y j) x :=
      ((sC i j x xU).contDiffAt (isOpen_ball.mem_nhds xU)).continuousAt.mul
        ((tru x xU).2.2.2.2.1 j).continuousAt
    exact ((piece 0).add (piece 1)).add (piece 2)
  let U₄ := W.c30rU Q
  let Φ := W.originalPhi Q.a Q.b
  let χ := fun y=>chiAngle (U₄ y) t
  let y₀ := F z
  have yW : y₀∈W.dom := phys.self_of_nhds.1
  have orig := W.produces_originalRotationChart Q.o orient Q.a Q.b Q.ψ
    Q.aDeriv Q.bDeriv Q.twistDeriv Q.aFlow Q.bFlow Q.twistFlow
  have US : ContDiffAt ℝ ∞ U₄ y₀ :=
    ((actual_originalU_smooth_on W.dom (W.originalErnst Q.a Q.b Q.ψ) orig.ernst.ernstSmooth)
      y₀ yW).contDiffAt (W.dom_open.mem_nhds yW)
  have ΦS : ContinuousAt Φ y₀ := (orig.phiSmooth.contDiffAt (W.dom_open.mem_nhds yW)).continuousAt
  have χs : ContinuousAt χ y₀ := (actual_chi_angle_contDiffAt U₄ t y₀ ∞ US).continuousAt
  have dd' : 0<registeredAngleD U₄ t y₀ := by
    rw [c30rRegisteredDOnPhysicalFiber W Q y₀ yW s sc,phys.self_of_nhds.2]
    have flo := c30rPhysicalDenominator_interval_floor Q s sc.1 sc.2 _
      (c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q _ hf)
    exact (sq_pos_of_pos flo.1).trans_le flo.2.2.1
  have χ₀ : χ y₀≠0 := by
    intro h0
    change 0<Complex.normSq (χ y₀) at dd'
    rw [h0,map_zero] at dd'
    exact lt_irrefl (0:ℝ) dd'
  have Q₁ : ContinuousAt (fun y=>writtenAngleQFirst (U₄ y) (Φ y) t) y₀ := by
    change ContinuousAt (fun y=>((Real.sin t:ℝ):ℂ)*Φ y/χ y) y₀
    exact (continuousAt_const.mul ΦS).div χs χ₀
  have Q₂ : ContinuousAt (fun y=>writtenAngleQSecond (U₄ y) t) y₀ := by
    change ContinuousAt (fun y=>(1:ℂ)-(1+((Real.cos t:ℝ):ℂ))/χ y) y₀
    exact continuousAt_const.sub (continuousAt_const.div χs χ₀)
  have cF : ContinuousAt F (I x) := fs.continuousAt
  have cI : Tendsto (F∘I) (𝓝 x) (𝓝 y₀) :=
    cF.tendsto.comp iS.continuousAt.tendsto
  have qone : Tendsto q₁ (𝓝 x) (𝓝 (q₁ x)) := Q₁.tendsto.comp cI
  have qtwo : Tendsto q₂ (𝓝 x) (𝓝 (q₂ x)) := Q₂.tendsto.comp cI
  have p0 : ContinuousAt p₁ x :=
    (Complex.reCLM.continuous.continuousAt (x:=q₁ x)).tendsto.comp qone
  have j0 : ContinuousAt j₁ x :=
    (Complex.imCLM.continuous.continuousAt (x:=q₁ x)).tendsto.comp qone
  have b0 : ContinuousAt b₂ x :=
    (Complex.imCLM.continuous.continuousAt (x:=q₂ x)).tendsto.comp qtwo
  have r0 : ContinuousAt r x :=
    continuousAt_const.sub (((p0.pow 2).add (j0.pow 2)).div_const 2)
  have coeff : ContinuousAt (fun y=>((N y,m y,r y,p₁ y,j₁ y,b₂ y,X y):ContactCoeff)) x :=
    Nm.prodMk (Mm.prodMk (r0.prodMk (p0.prodMk (j0.prodMk (b0.prodMk Xm)))))
  have normAt : sq3 (X x)=2*m x*r x-(p₁ x^2+j₁ x^2)^2/4-b₂ x^2 := by
    have len := Hx.2.2.2.1
    simpa only [zero,sub_zero] using len
  obtain ⟨δ,δp,vanish⟩:=c30rTod5_the_actual_contact_gap_vanishes_near_any_true_native_zero h N m r p₁ j₁ b₂
    X Z K c E B E₁ B₁ C x R hr hh hS hDet nU (fun y hy=>(cb y hy).1) mU Hx.2.1 zU
    coeff rfl normAt zero (fun y hy=>(room hy).2.2.2.2.2.2.2)
    (fun y hy=>⟨(basis y hy).1,(basis y hy).2.1⟩) (fun y hy=>(cb y hy).2.2.1)
    (fun y hy=>(cb y hy).2.2.2.2.1) (fun y hy=>(cb y hy).2.2.2.2.2.1)
    (fun y hy=>(cb y hy).2.2.2.2.2.2)
  have inside : ∀ᶠ y in 𝓝 x,y∈ball x δ := ball_mem_nhds x δp
  exact inside.mono (fun y hy=>vanish hy)

#print axioms c30rTod5_a_zero_of_the_nonnegative_true_contact_gap_on_the_same_positive_angle_maximal_graph_is_open
end
end EMClassification.Tod4
