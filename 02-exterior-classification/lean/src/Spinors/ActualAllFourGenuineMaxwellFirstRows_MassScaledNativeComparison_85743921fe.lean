import integration_tod3.SpinActualOneOriginalADMChartReturnsItsOwnFullUnscaledMaxwellFieldAndRadialGreenPriceFromTheTruePhysicalComponentsWithoutRescalingTheInput
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SwitchedFlux PairedGeometry RestHarmonic EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

structure ActualOldUnscaledMaxwellAndErnstRowsAtThePhysicalMass
    (gC:SpatialCov2) (TV ZV:SpaceModel→Tangent) (Er Φ:SpaceModel→ℂ) (β:ℂ) (Λ:SpaceModel→ℝ)
    (S:ActualPairSlot) (E X:V3) (y:SpaceModel) (L μ:ℝ):Prop where
  hdet:IsUnit (gC y).det
  sy:∀i j,gC y i j=gC y j i
  pos:∀v:V3,v≠0→0<spinPhysicalQuadratic (gC y) v
  slots:∀i j,|(‖μ⁻¹ • y‖^2 • gC y) i j|≤2
  inv:∀i j,|((‖μ⁻¹ • y‖^2 • gC y)⁻¹) i j|≤2
  priced:ActualOuterErnstFourRealPrices (fun z=>Er (μ • z)) (fun z=>Φ (μ • z)) β L (μ⁻¹ • y)
  lower:‖μ⁻¹ • y‖/2≤Λ y
  upper:Λ y≤L*‖μ⁻¹ • y‖
  lapse:Λ y≤S.n
  graph:ActualOriginalWeakGraphForSharpSpinRimAt (gC y) (Λ y) S.n X L ‖μ⁻¹ • y‖
  re:S.p=(actualWeakErnstP Er y).re
  first:S.a=(actualWeakErnstC Er Φ y).re
  second:S.j=(actualWeakErnstC Er Φ y).im
  square:(fun x=>(Λ x)^2)=ᶠ[𝓝 y] fun x=>(actualWeakErnstP Er x).re^2+(-(actualWeakErnstP Er x).im)^2+(actualWeakErnstC Er Φ x).re^2+(actualWeakErnstC Er Φ x).im^2-1
  ljet:DifferentiableAt ℝ Λ y
  pjet:DifferentiableAt ℝ (fun x=>(actualWeakErnstP Er x).re) y
  bjet:DifferentiableAt ℝ (fun x=> -(actualWeakErnstP Er x).im) y
  ajet:DifferentiableAt ℝ (fun x=>(actualWeakErnstC Er Φ x).re) y
  jjet:DifferentiableAt ℝ (fun x=>(actualWeakErnstC Er Φ x).im) y
  shift:sq3 X-S.n^2= -((Λ y)^2)
  maxwell:let d:=fun f=>actualNativeFrameD gC f y
          d (fun x=>(actualWeakErnstP Er x).re)=S.n • E-cross3 X S.magnetic ∧
          d (fun x=> -(actualWeakErnstP Er x).im)=(-S.n) • S.magnetic-cross3 X E ∧
          d (fun x=>(actualWeakErnstC Er Φ x).re)=S.n • S.E₁-cross3 X S.B₁ ∧
          d (fun x=>(actualWeakErnstC Er Φ x).im)=(-S.n) • S.B₁-cross3 X S.E₁
  Ereal:TV y=(actualSpinFrame (gC y)).mulVec (EStar S E (-(actualWeakErnstP Er y).im))
  Zreal:ZV y=(actualSpinFrame (gC y)).mulVec (cross3 X S.c)


theorem actual_spin_each_Ernst_Maxwell_and_graph_registration_in_the_true_unchanged_H_has_the_correct_covariance_in_the_bare_local_mass_scaled_array
    (gC:SpatialCov2) (TV ZV:SpaceModel→Tangent) (Er Φ:SpaceModel→ℂ) (β:ℂ) (Λ:SpaceModel→ℝ)
    (S:ActualPairSlot) (E X:V3) (x:SpaceModel) (L μ:ℝ) (mp:0<μ)
    (J:ActualOldUnscaledMaxwellAndErnstRowsAtThePhysicalMass gC TV ZV Er Φ β Λ S E X (μ • x) L μ):
    ActualLocalRealCartesianMaxwellAndErnstRowsAt (fun z=>gC (μ • z))
      (fun z=>μ • TV (μ • z)) (fun z=>μ • ZV (μ • z)) (fun z=>Er (μ • z)) (fun z=>Φ (μ • z)) β
      (fun z=>Λ (μ • z)) (actualSpinTheOldPairInOriginalMassUnits μ S) (μ • E) X x L:=by
  have xx:μ⁻¹ • μ • x=x:=by rw [smul_smul,inv_mul_cancel₀ mp.ne',one_smul]
  have deriv:HasFDerivAt (fun z:SpaceModel=>μ • z) (μ • ContinuousLinearMap.id ℝ SpaceModel) x:=(hasFDerivAt_id (𝕜:=ℝ) x).const_smul μ
  let Q:=actualSpinTheOldPairInOriginalMassUnits μ S
  let P:=fun y=>(actualWeakErnstP Er y).re
  let b:=fun y=> -(actualWeakErnstP Er y).im
  let a:=fun y=>(actualWeakErnstC Er Φ y).re
  let j:=fun y=>(actualWeakErnstC Er Φ y).im
  let d:=fun f=>actualNativeFrameD gC f (μ • x)
  have cov (f:SpaceModel→ℝ) (df:DifferentiableAt ℝ f (μ • x)):
      actualNativeFrameD (fun z=>gC (μ • z)) (fun z=>f (μ • z)) x=μ • d f:=
    actual_spin_the_true_old_cartesian_native_gradient_after_mass_dilation_is_the_correct_multiple_in_the_same_physical_triad gC f μ x df
  have cx (u:V3):cross3 X (μ • u)=μ • cross3 X u:=by
    ext i;fin_cases i <;> simp [cross3] <;> ring
  obtain ⟨_,_,_,es,zs,_⟩:=actual_spin_the_dilated_pair_preserves_the_old_threshold_and_divergence_flux_vectors_and_rescales_only_the_native_first_order_fields S E X (b (μ • x)) μ
  refine ⟨J.hdet,J.sy,J.pos,by simpa only [xx] using J.slots,by simpa only [xx] using J.inv,by simpa only [xx] using J.priced,by simpa only [xx] using J.lower,by simpa only [xx] using J.upper,J.lapse,by change ActualOriginalWeakGraphForSharpSpinRimAt (gC (μ • x)) (Λ (μ • x)) S.n X L ‖x‖;simpa only [xx] using J.graph,J.re,J.first,J.second,?_,J.ljet.comp x deriv.differentiableAt,J.pjet.comp x deriv.differentiableAt,J.bjet.comp x deriv.differentiableAt,J.ajet.comp x deriv.differentiableAt,J.jjet.comp x deriv.differentiableAt,J.shift,?_,?_,?_⟩
  · exact J.square.comp_tendsto deriv.continuousAt.tendsto
  · have four:=J.maxwell
    change d P=S.n • E-cross3 X S.magnetic ∧ d b=(-S.n) • S.magnetic-cross3 X E ∧ d a=S.n • S.E₁-cross3 X S.B₁ ∧ d j=(-S.n) • S.B₁-cross3 X S.E₁ at four
    let D:=fun f:SpaceModel→ℝ=>actualNativeFrameD (fun z=>gC (μ • z)) (fun z=>f (μ • z)) x
    change D P=S.n • μ • E-cross3 X (μ • S.magnetic) ∧ D b=(-S.n) • μ • S.magnetic-cross3 X (μ • E) ∧ D a=S.n • μ • S.E₁-cross3 X (μ • S.B₁) ∧ D j=(-S.n) • μ • S.B₁-cross3 X (μ • S.E₁)
    dsimp only [D]
    rw [cov P J.pjet,cov b J.bjet,cov a J.ajet,cov j J.jjet,four.1,four.2.1,four.2.2.1,four.2.2.2]
    simp only [cx,smul_sub,smul_comm μ S.n,smul_comm μ (-S.n),and_self]
  · change μ • TV (μ • x)=(actualSpinFrame (gC (μ • x))).mulVec (EStar Q (μ • E) (b (μ • x)))
    rw [es,Matrix.mulVec_smul,J.Ereal]
  · change μ • ZV (μ • x)=(actualSpinFrame (gC (μ • x))).mulVec (cross3 X Q.c)
    rw [zs,Matrix.mulVec_smul,J.Zreal]

#print axioms actual_spin_each_Ernst_Maxwell_and_graph_registration_in_the_true_unchanged_H_has_the_correct_covariance_in_the_bare_local_mass_scaled_array
end
end EMClassification.Tod3.SpinEnd