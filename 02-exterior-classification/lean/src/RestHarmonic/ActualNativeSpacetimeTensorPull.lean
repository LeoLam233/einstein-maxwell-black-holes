import integration_tod3.RestActualHarmonicAdaptedTube
import integration_tod3.StationaryActualAffineChartTensor

/-! Native spacetime tensor pullback on a real written flow product.
Both fields are read by the actual derivative of the same map. The
stationary equality holds across all translates, not merely on one
chosen ambient chart. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ∞ M]

def restMassActualNativeSpacetimeTensorPull (s : SpaceTimeModel→M) (B : MetricField M) : Cov2 :=
  fun x=>Matrix.of (fun i j=>
    B (s x) (mfderiv NativeSpaceTimeModel STModel s x (eAxis i))
      (mfderiv NativeSpaceTimeModel STModel s x (eAxis j)))

theorem rest_mass_actual_native_spacetime_tensor_reads_any_written_ambient
    (s : SpaceTimeModel→M) (B : MetricField M) (x : SpaceTimeModel) (a : M)
    (hS : ContMDiffAt NativeSpaceTimeModel STModel ∞ s x)
    (hx : s x∈(extChartAt STModel a).source) :
    restMassActualNativeSpacetimeTensorPull s B x=
      actualCoordinatePull (extChartAt STModel a ∘ s) (coordTensor B a) x := by
  let e := extChartAt STModel a
  let f := e ∘ s
  let y := s x
  have Hy : f x∈e.target := e.map_source hx
  have E : ContMDiffAt STModel NativeSpaceTimeModel ∞ e y := by
    have Es : ContMDiffOn STModel NativeSpaceTimeModel ∞ e e.source := by
      simpa only [e,extChartAt_source] using
        (contMDiffOn_extChartAt : ContMDiffOn STModel NativeSpaceTimeModel ∞
          (extChartAt STModel a) (chartAt SpaceTimeModel a).source)
    exact Es.contMDiffAt ((isOpen_extChartAt_source a).mem_nhds hx)
  have F := (contMDiffAt_iff_contDiffAt.mp (E.comp x hS)).differentiableAt (by simp)
  have iC : ContMDiffOn NativeSpaceTimeModel STModel ∞ e.symm e.target := contMDiffOn_extChartAt_symm a
  have hInv : MDifferentiableAt NativeSpaceTimeModel STModel e.symm (f x) :=
    (iC.contMDiffAt ((isOpen_extChartAt_target a).mem_nhds Hy)).mdifferentiableAt (by simp)
  have α : s=ᶠ[𝓝 x](e.symm ∘ f) :=
    (hS.continuousAt.eventually ((isOpen_extChartAt_source a).mem_nhds hx)).mono
      (fun w hw=>(e.left_inv hw).symm)
  have A := (hInv.hasMFDerivAt.comp x F.hasFDerivAt.hasMFDerivAt)
  have J := (A.congr_of_eventuallyEq α).mfderiv
  have val : e.symm (f x)=y := e.left_inv hx
  ext i j
  change B y (mfderiv NativeSpaceTimeModel STModel s x (eAxis i))
    (mfderiv NativeSpaceTimeModel STModel s x (eAxis j))=actualCoordinatePull f (coordTensor B a) x i j
  rw [actual_coordinatePull_chartB f _ _ F,chartB_physical]
  change _=B (e.symm (f x))
    (mfderiv NativeSpaceTimeModel STModel e.symm (f x) (fderiv ℝ f x (eAxis i)))
    (mfderiv NativeSpaceTimeModel STModel e.symm (f x) (fderiv ℝ f x (eAxis j)))
  rw [val,J]
  rfl

theorem rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor
    (s : SpaceTimeModel→M) (B : MetricField M) (BC : SmoothTwoTensor B)
    (U : Set SpaceTimeModel) (Uo : IsOpen U) (sC : ContMDiffOn NativeSpaceTimeModel STModel ∞ s U)
    (i j : Ix4) :
    ContDiffOn ℝ ∞ (fun y=>restMassActualNativeSpacetimeTensorPull s B y i j) U := by
  intro x hx
  let a := s x
  let e := extChartAt STModel a
  let V := U∩s ⁻¹' e.source
  have xV : x∈V := ⟨hx,mem_extChartAt_source a⟩
  have Vo : IsOpen V := sC.continuousOn.isOpen_inter_preimage Uo (isOpen_extChartAt_source a)
  let f := e ∘ s
  have Es : ContMDiffOn STModel NativeSpaceTimeModel ∞ e e.source := by
    simpa only [e,extChartAt_source] using
      (contMDiffOn_extChartAt : ContMDiffOn STModel NativeSpaceTimeModel ∞
        (extChartAt STModel a) (chartAt SpaceTimeModel a).source)
  have fC : ContDiffOn ℝ ∞ f V :=
    contMDiffOn_iff_contDiffOn.mp (Es.comp (sC.mono inter_subset_left) (fun _ h=>h.2))
  have Bc : ∀ i j,ContDiffOn ℝ ∞ (fun z=>coordTensor B a z i j) e.target :=
    actualWrittenMetric_coefficient_contDiffOn B BC a
  have W := actual_coordinatePull_smoothOn (coordTensor B a) f V e.target Vo fC
    (fun _ hy=>e.map_source hy.2) Bc i j
  have E : (fun y=>restMassActualNativeSpacetimeTensorPull s B y i j)=ᶠ[𝓝 x]
      (fun y=>actualCoordinatePull f (coordTensor B a) y i j) := by
    filter_upwards [Vo.eventually_mem xV] with y hy
    exact congrArg (fun G : Matrix Ix4 Ix4 ℝ=>G i j)
      (rest_mass_actual_native_spacetime_tensor_reads_any_written_ambient s B y a
        ((sC y hy.1).contMDiffAt (Uo.mem_nhds hy.1)) hy.2)
  exact ((W x xV).contDiffAt (Vo.mem_nhds xV)).congr_of_eventuallyEq E |>.contDiffWithinAt

omit [IsManifold STModel ∞ M] in
theorem rest_mass_actual_native_finite_translation_reads_same_tensor
    (φ : StationaryFlow M) (s : SpaceTimeModel→M) (B : MetricField M) (st : StationaryTensor φ B)
    (x : SpaceTimeModel) (t c : ℝ)
    (xS : MDifferentiableAt NativeSpaceTimeModel STModel s x)
    (yS : MDifferentiableAt NativeSpaceTimeModel STModel s (x+t • eAxis 0))
    (translate : (fun y=>s (y+t • eAxis 0))=ᶠ[𝓝 x](φ.eval (c*t) ∘ s)) :
    restMassActualNativeSpacetimeTensorPull s B (x+t • eAxis 0)=
      restMassActualNativeSpacetimeTensorPull s B x := by
  let y := x+t • eAxis 0
  let f := φ.eval (c*t)
  let b := fun z : SpaceTimeModel=>z+t • eAxis 0
  have bD : HasMFDerivAt NativeSpaceTimeModel NativeSpaceTimeModel b x
      (ContinuousLinearMap.id ℝ SpaceTimeModel) :=
    ((hasFDerivAt_id x).add_const _).hasMFDerivAt
  have fD := ((st (c*t)).1.contMDiffAt (x:=s x)).mdifferentiableAt (by simp)
  have D₁ := (yS.hasMFDerivAt.comp x bD).congr_of_eventuallyEq translate.symm
  have D₂ := fD.hasMFDerivAt.comp x xS.hasMFDerivAt
  have V (i : Ix4) :
      mfderiv NativeSpaceTimeModel STModel s y (eAxis i)=
        mfderiv STModel STModel f (s x) (mfderiv NativeSpaceTimeModel STModel s x (eAxis i)) := by
    have T := D₁.mfderiv.symm.trans D₂.mfderiv
    have J := congrArg (fun L : SpaceTimeModel→L[ℝ]SpaceTimeModel=>L (eAxis i)) T
    exact J
  have atX : s y=f (s x) := translate.self_of_nhds
  ext i j
  change B (s y) (mfderiv NativeSpaceTimeModel STModel s y (eAxis i))
    (mfderiv NativeSpaceTimeModel STModel s y (eAxis j))=
      B (s x) (mfderiv NativeSpaceTimeModel STModel s x (eAxis i))
        (mfderiv NativeSpaceTimeModel STModel s x (eAxis j))
  rw [V i,V j,atX]
  exact ((st (c*t)).2 (s x) _ _).symm

#print axioms rest_mass_actual_native_spacetime_tensor_reads_any_written_ambient
#print axioms rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor
#print axioms rest_mass_actual_native_finite_translation_reads_same_tensor
end
end EMClassification.Tod3.RestHarmonic
