import integration_tod3.StationaryActualGlobalThetaRead

/-! Actual first-order regularity of the global physical Theta in
an arbitrary original ambient chart. The complex Ernst expression
is read from the same original Killing vector and primitive derivatives. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci StationaryTransform Tod4
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actual_oldWrittenNorm_reads_original (H : ClassificationInput (M:=M) (S:=S))
    (p : M) (x : SpaceTimeModel) (hx : x∈(extChartAt STModel p).target) :
    writtenStationaryNorm (coordTensor H.g p) (writtenGenerator H.flow p) x=
      -(H.g ((extChartAt STModel p).symm x)
        (H.T ((extChartAt STModel p).symm x)) (H.T ((extChartAt STModel p).symm x))) := by
  let e := extChartAt STModel p
  let y := e.symm x
  have read : mfderiv STModel STModel e.symm x (writtenGenerator H.flow p x)=H.T y := by
    rw [writtenGenerator_eq_actual H p x hx]
    exact physicalTangent_chart_right_inverse p x hx (H.T y)
  unfold writtenStationaryNorm
  rw [chartB_physical,read]

theorem actual_oldPhysicalErnst_differentiable
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (a b ψ : M→ℝ) (p : M) (x : SpaceTimeModel)
    (hx : x∈(extChartAt STModel p).target) (hd : (extChartAt STModel p).symm x∈H.outside)
    (ha : ∀ y∈H.outside,HasMFDerivAt STModel RModel a y (H.F y (H.T y)))
    (hb : ∀ y∈H.outside,HasMFDerivAt STModel RModel b y (actualOrientedDual o H.g H.F y (H.T y)))
    (hs : ∀ y∈H.outside,HasMFDerivAt STModel RModel ψ y (actualCorrectedTwistTwo H o a b y (H.T y))) :
    DifferentiableAt ℝ (actualPhysicalErnst H a b ψ ∘ (extChartAt STModel p).symm) x := by
  let e := extChartAt STModel p
  let G := coordTensor H.g p
  let V := writtenGenerator H.flow p
  let fn := fun y=>writtenStationaryNorm G V y
  let A := a ∘ e.symm
  let B := b ∘ e.symm
  let C := ψ ∘ e.symm
  have J := actualMetricConnectionAt H.g H.g_smooth H.lorentz p x hx
  have L := (actualStationaryTensor_lieClosed H H.g H.metric_stationary H.g_smooth p x hx).1
  have nd : DifferentiableAt ℝ fn x :=
    ((((J.B.differentiableAt (by decide)).clm_apply L).clm_apply L)).neg
  have ad := (actualOriginalPrimitive_chartDerivative H H.F a p x hx (ha _ hd)).differentiableAt
  have bd := (actualOriginalPrimitive_chartDerivative H (actualOrientedDual o H.g H.F) b p x hx (hb _ hd)).differentiableAt
  have cd := (actualOriginalPrimitive_chartDerivative H (actualCorrectedTwistTwo H o a b) ψ p x hx (hs _ hd)).differentiableAt
  let re := fun y=>fn y-(A y)^2-(B y)^2
  have rD : DifferentiableAt ℝ re x := (nd.sub (ad.pow 2)).sub (bd.pow 2)
  have R : DifferentiableAt ℝ (fun y=>(re y:ℂ)) x := Complex.ofRealCLM.differentiableAt.comp x rD
  have I : DifferentiableAt ℝ (fun y=>(C y:ℂ)) x := Complex.ofRealCLM.differentiableAt.comp x cd
  have loc : ∀ᶠ y in 𝓝 x,y∈e.target := (isOpen_extChartAt_target p).mem_nhds hx
  have q : (actualPhysicalErnst H a b ψ ∘ e.symm)=ᶠ[𝓝 x] (fun y=>(re y:ℂ)+Complex.I*(C y:ℂ)) :=
    loc.mono (fun y hy=>by
      have E := actual_oldWrittenNorm_reads_original H p y hy
      apply Complex.ext
      · simp only [Function.comp_apply,actualPhysicalErnst,Complex.add_re,Complex.mul_re,
          Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
        change _=fn y-(A y)^2-(B y)^2
        rw [show fn y=-(H.g (e.symm y) (H.T (e.symm y)) (H.T (e.symm y))) from E]
        rfl
      · simp [Function.comp_apply,actualPhysicalErnst,C,Complex.mul_im])
  exact (R.add (I.const_mul Complex.I)).congr_of_eventuallyEq q

theorem actual_physicalTheta_chartPoint
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (a b ψ : M→ℝ) (s : ℝ) (p : M) (x : SpaceTimeModel)
    (hx : x∈(extChartAt STModel p).target) :
    let χ := actualPhysicalChi H a b ψ s ((extChartAt STModel p).symm x)
    coordTensor (actualPhysicalTheta H o a b ψ s) p x=
      (s-1) • (χ.re • actualOldCorrectedRe H o a b p x+χ.im • actualOldCorrectedIm H o a b p x) := by
  rw [←actual_originalCorrectedRe_chart H o a b p x hx,actualOldCorrectedIm_is_physical H o a b p x]
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,coordTensor,actualPhysicalTheta,smul_apply,add_apply]

set_option maxHeartbeats 960000 in
theorem actual_oldPhysicalTheta_metricJet
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (a b ψ : M→ℝ) (s : ℝ) (p : M) (x : SpaceTimeModel)
    (hx : x∈(extChartAt STModel p).target) (hd : (extChartAt STModel p).symm x∈H.outside)
    (ha : ∀ y∈H.outside,HasMFDerivAt STModel RModel a y (H.F y (H.T y)))
    (hb : ∀ y∈H.outside,HasMFDerivAt STModel RModel b y (actualOrientedDual o H.g H.F y (H.T y)))
    (hs : ∀ y∈H.outside,HasMFDerivAt STModel RModel ψ y (actualCorrectedTwistTwo H o a b y (H.T y))) :
    MetricJetAt (coordTensor (actualPhysicalTheta H o a b ψ s) p) x := by
  let e := extChartAt STModel p
  let R := actualOldCorrectedRe H o a b p
  let I := actualOldCorrectedIm H o a b p
  let χ := actualPhysicalChi H a b ψ s ∘ e.symm
  have hj := actual_oldCorrected_pair_production H o a b p x hx hd (ha _ hd) (hb _ hd)
  have ED := actual_oldPhysicalErnst_differentiable H o a b ψ p x hx hd ha hb hs
  have eχ : χ=(fun y=>((1+(s:ℂ))/2)+(((s:ℂ)-1)/2)*(actualPhysicalErnst H a b ψ (e.symm y))) := by
    funext y
    simp only [χ,actualPhysicalChi,denominator,Function.comp_apply]
    ring
  have cD : DifferentiableAt ℝ χ x := by
    rw [eχ]
    exact (differentiableAt_const _).add (ED.const_mul _)
  have qr : DifferentiableAt ℝ (fun y=>(χ y).re) x := Complex.reCLM.differentiableAt.comp x cD
  have qi : DifferentiableAt ℝ (fun y=>(χ y).im) x := Complex.imCLM.differentiableAt.comp x cD
  intro i j
  have loc : ∀ᶠ y in 𝓝 x,y∈e.target := (isOpen_extChartAt_target p).mem_nhds hx
  have pEq : (fun y=>coordTensor (actualPhysicalTheta H o a b ψ s) p y i j)=ᶠ[𝓝 x]
      (fun y=>(s-1)*((χ y).re*R y i j+(χ y).im*I y i j)) :=
    loc.mono (fun y hy=>congrArg (fun K : Mat=>K i j) (actual_physicalTheta_chartPoint H o a b ψ s p y hy))
  exact (((qr.mul (hj.1.1 i j)).add (qi.mul (hj.2.1 i j))).const_mul (s-1)).congr_of_eventuallyEq pEq

theorem actual_oldPhysicalTheta_alt
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (a b ψ : M→ℝ) (s : ℝ) (p : M) (x : SpaceTimeModel)
    (hx : x∈(extChartAt STModel p).target) (hd : (extChartAt STModel p).symm x∈H.outside)
    (ha : ∀ y∈H.outside,HasMFDerivAt STModel RModel a y (H.F y (H.T y)))
    (hb : ∀ y∈H.outside,HasMFDerivAt STModel RModel b y (actualOrientedDual o H.g H.F y (H.T y))) :
    (coordTensor (actualPhysicalTheta H o a b ψ s) p x).transpose=
      -coordTensor (actualPhysicalTheta H o a b ψ s) p x := by
  have hj := actual_oldCorrected_pair_production H o a b p x hx hd (ha _ hd) (hb _ hd)
  rw [actual_physicalTheta_chartPoint H o a b ψ s p x hx]
  simp only [Matrix.transpose_smul,Matrix.transpose_add,hj.1.2.1,hj.2.2.1,smul_neg]
  rw [←neg_add,smul_neg]

#print axioms actual_oldPhysicalErnst_differentiable
#print axioms actual_physicalTheta_chartPoint
#print axioms actual_oldPhysicalTheta_metricJet
#print axioms actual_oldPhysicalTheta_alt
end
end EMClassification.Tod3.ChartCovariance

