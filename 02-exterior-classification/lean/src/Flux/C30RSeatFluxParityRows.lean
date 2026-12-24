import _native_ldh_flux_15.C30RSeatFluxParity
import _native_ldh_flux_15.C30RSeatFluxFrameCovariance
import _native_ldh_flux_15.C30RSeatFluxNativeTransition
import _native_ldh_flux_15.C30RSeatFluxActualSlot

/-! Covariant Maxwell-row transport on the genuine change of preferred
spatial frames. The hypotheses are ordinary scalar germs and geometry;
no Cartesian Maxwell row is an overlap input. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd SwitchedFlux PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance Recovery KNConverse EMClassification.PairedFlux
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 5000
theorem the_actual_four_Maxwell_rows_transport_through_either_cartesian_orientation
    (h g:SpatialCov2)(T:SpaceModel→SpaceModel)(D:SpaceModel→L[ℝ]SpaceModel)(x:SpaceModel)
    (dT:HasFDerivAt T D x)(R:SpinRealMatrix)(orth:R*R.transpose=1)
    (legs:actualSpatialTransferMatrix D*actualSpinFrame (g x)=actualSpinFrame (h (T x))*R)
    (E F E₀ F₀:SpaceModel→ℂ)
    (he:E₀=ᶠ[𝓝 x] E∘T)(hf:F₀=ᶠ[𝓝 x] F∘T)
    (pd:DifferentiableAt ℝ (actualWeakErnstP E) (T x))
    (cd:DifferentiableAt ℝ (actualWeakErnstC E F) (T x))
    (s:ActualPairSlot)(e X:V3)(old:PaperFourRows h (T x) s e X E F):
    PaperFourRows g x (changePairedFrame R.transpose s) (R.transpose *ᵥ e) (signedComparisonShift R.transpose X) E₀ F₀ := by
  have pg:(actualWeakErnstP E₀)=ᶠ[𝓝 x] (actualWeakErnstP E)∘T:=by
    filter_upwards [he] with z eq
    exact congrArg (fun a:ℂ=>((1-a)/2)⁻¹-1) eq
  have cg:(actualWeakErnstC E₀ F₀)=ᶠ[𝓝 x] (actualWeakErnstC E F)∘T:=by
    filter_upwards [he,hf] with z ae af
    change F₀ z/((1-E₀ z)/2)=F (T z)/((1-E (T z))/2)
    rw [show E₀ z=E (T z) from ae, show F₀ z=F (T z) from af]
  let P:=actualWeakErnstP E;let P₀:=actualWeakErnstP E₀
  let C:=actualWeakErnstC E F;let C₀:=actualWeakErnstC E₀ F₀
  let dr:=one_actual_chart_transition_transports_any_measured_native_scalar_derivative h g T D x dT R legs
  have pr:=dr (fun z=>(P₀ z).re) (fun z=>(P z).re)
    (pg.mono (fun z eq=>congrArg Complex.re eq)) (Complex.reCLM.differentiableAt.comp (T x) pd)
  have pi:=dr (fun z=> -(P₀ z).im) (fun z=> -(P z).im)
    (pg.mono (fun z eq=>congrArg (fun c:ℂ=> -c.im) eq)) ((Complex.imCLM.differentiableAt.comp (T x) pd).neg)
  have cr:=dr (fun z=>(C₀ z).re) (fun z=>(C z).re)
    (cg.mono (fun z eq=>congrArg Complex.re eq)) (Complex.reCLM.differentiableAt.comp (T x) cd)
  have ci:=dr (fun z=>(C₀ z).im) (fun z=>(C z).im)
    (cg.mono (fun z eq=>congrArg Complex.im eq)) (Complex.imCLM.differentiableAt.comp (T x) cd)
  obtain ⟨p0,p1,c0,c1⟩:=old
  change actualNativeFrameD h (fun z=>(P z).re) (T x)=_ at p0
  change actualNativeFrameD h (fun z=> -(P z).im) (T x)=_ at p1
  change actualNativeFrameD h (fun z=>(C z).re) (T x)=_ at c0
  change actualNativeFrameD h (fun z=>(C z).im) (T x)=_ at c1
  have ot:R.transpose.transpose*R.transpose=1:=by simpa only [Matrix.transpose_transpose] using orth
  have xc:=every_true_orthogonal_triad_transports_the_same_physical_cross_through_its_signed_comparison_shift R.transpose ot
  refine ⟨?_,?_,?_,?_⟩
  · change actualNativeFrameD g (fun z=>(P₀ z).re) x=_
    rw [pr,p0,Matrix.mulVec_sub,Matrix.mulVec_smul,xc];rfl
  · change actualNativeFrameD g (fun z=> -(P₀ z).im) x=_
    rw [pi,p1,Matrix.mulVec_sub,Matrix.mulVec_smul,xc];rfl
  · change actualNativeFrameD g (fun z=>(C₀ z).re) x=_
    rw [cr,c0,Matrix.mulVec_add,Matrix.mulVec_smul,xc];rfl
  · change actualNativeFrameD g (fun z=>(C₀ z).im) x=_
    rw [ci,c1,Matrix.mulVec_sub,Matrix.mulVec_smul,xc];rfl

#print axioms the_actual_four_Maxwell_rows_transport_through_either_cartesian_orientation
end
end EMClassification.Tod3.C30RSeatFlux
