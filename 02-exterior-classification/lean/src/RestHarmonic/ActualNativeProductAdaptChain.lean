import integration_tod3.RestActualNativeSpacetimeTensorPull

/-! The true full product and its thin spatial section describe the
same induced geometry. Ambient charts are only used as local reads;
the composition and its first derivatives refer to the same map. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ∞ M]

theorem rest_mass_actual_native_full_spacetime_pull_composes
    (s : SpaceTimeModel→M) (B : MetricField M) (f : SpaceTimeModel→SpaceTimeModel)
    (z : SpaceTimeModel) (sC : ContMDiffAt NativeSpaceTimeModel STModel ∞ s (f z))
    (fC : ContDiffAt ℝ ∞ f z) :
    restMassActualNativeSpacetimeTensorPull (s ∘ f) B z=
      actualCoordinatePull f (restMassActualNativeSpacetimeTensorPull s B) z := by
  let a := s (f z)
  let E := extChartAt STModel a
  let w := E ∘ s
  have at0 : s (f z)∈E.source := mem_extChartAt_source a
  have via : ContMDiffAt NativeSpaceTimeModel STModel ∞ (s ∘ f) z :=
    sC.comp z (contMDiffAt_iff_contDiffAt.mpr fC)
  have left := rest_mass_actual_native_spacetime_tensor_reads_any_written_ambient
    (s ∘ f) B z a via at0
  have right := rest_mass_actual_native_spacetime_tensor_reads_any_written_ambient
    s B (f z) a sC at0
  have C : ContMDiffAt STModel NativeSpaceTimeModel ∞ E a := by
    have Z : ContMDiffOn STModel NativeSpaceTimeModel ∞ E E.source := by
      simpa only [E,extChartAt_source] using (contMDiffOn_extChartAt :
        ContMDiffOn STModel NativeSpaceTimeModel ∞ (extChartAt STModel a) (chartAt SpaceTimeModel a).source)
    exact Z.contMDiffAt ((isOpen_extChartAt_source a).mem_nhds at0)
  have wd : DifferentiableAt ℝ w (f z) :=
    (contMDiffAt_iff_contDiffAt.mp (C.comp (f z) sC)).differentiableAt (by simp)
  rw [left]
  change actualCoordinatePull (w ∘ f) (coordTensor B a) z=_
  rw [rest_mass_actual_coord_two_pull_comp w f _ z wd (fC.differentiableAt (by simp))]
  change (actualChartJacobian f z).transpose*actualCoordinatePull w (coordTensor B a) (f z)*actualChartJacobian f z=
    (actualChartJacobian f z).transpose*restMassActualNativeSpacetimeTensorPull s B (f z)*actualChartJacobian f z
  exact congrArg (fun Y : Matrix Ix4 Ix4 ℝ=>(actualChartJacobian f z).transpose*Y*actualChartJacobian f z) right.symm

omit [IsManifold STModel ∞ M] in
theorem rest_mass_actual_thin_physical_section_is_same_full_spatial_block
    (s : SpaceTimeModel→M) (B : MetricField M)
    (τ : ℝ) (x : SpaceModel) (S : MDifferentiableAt NativeSpaceTimeModel STModel s (restTimeWrittenSlice τ x)) :
    restMassActualNativeSpatialSectionPull (s ∘ restTimeWrittenSlice τ) B x=
      restMassPhysicalSpatialBlock (restMassActualNativeSpacetimeTensorPull s B) (restTimeWrittenSlice τ x) := by
  let r := restTimeWrittenSlice τ
  let L := mfderiv NativeSpaceTimeModel STModel s (r x)
  have D : HasMFDerivAt NativeSpaceModel NativeSpaceTimeModel r x restSpatialToSpaceTime :=
    (rest_time_written_slice_hasFDerivAt τ x).hasMFDerivAt
  have J := (S.hasMFDerivAt.comp x D).mfderiv
  have C (i : Ix3) : mfderiv NativeSpaceModel STModel (s ∘ r) x (endUnitAxis i)=
      L (eAxis i.succ) := by
    have Eq := congrArg (fun A : SpaceModel→L[ℝ]SpaceTimeModel=>A (endUnitAxis i)) J
    change mfderiv NativeSpaceModel STModel (s ∘ r) x (endUnitAxis i)=
      L (restSpatialToSpaceTime (endUnitAxis i)) at Eq
    rwa [rest_spatial_to_true_axes] at Eq
  ext i j
  change B (s (r x)) (mfderiv NativeSpaceModel STModel (s ∘ r) x (endUnitAxis i))
    (mfderiv NativeSpaceModel STModel (s ∘ r) x (endUnitAxis j))=
      B (s (r x)) (L (eAxis i.succ)) (L (eAxis j.succ))
  rw [C i,C j]

#print axioms rest_mass_actual_native_full_spacetime_pull_composes
#print axioms rest_mass_actual_thin_physical_section_is_same_full_spatial_block
end
end EMClassification.Tod3.RestHarmonic
