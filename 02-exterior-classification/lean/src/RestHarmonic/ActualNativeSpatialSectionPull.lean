import integration_tod3.RestActualSpatialKomarAtlas

/-! A genuine stationary section need not fit into one ambient
chart over its whole spatial coordinate window. Define its
physical pullback through the actual manifold derivative and
read it near each point in any ambient chart containing that
point. The harmonic tail is thereby included without a global
ambient chart assumption. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

abbrev NativeSpaceModel := 𝓘(ℝ,SpaceModel)
abbrev NativeSpaceTimeModel := 𝓘(ℝ,SpaceTimeModel)

def restMassActualNativeSpatialSectionPull (s : SpaceModel→M) (B : MetricField M) : SpatialCov2 :=
  fun x=>Matrix.of (fun i j=>
    B (s x) (mfderiv NativeSpaceModel STModel s x (endUnitAxis i))
      (mfderiv NativeSpaceModel STModel s x (endUnitAxis j)))

theorem rest_mass_actual_native_section_true_written_Cinfty
    (s : SpaceModel→M) (U : Set SpaceModel) (a : M) (hS : ContMDiffOn NativeSpaceModel STModel ∞ s U) :
    ContDiffOn ℝ ∞ (extChartAt STModel a ∘ s) (U∩s ⁻¹' (extChartAt STModel a).source) := by
  let e := extChartAt STModel a
  have ES : ContMDiffOn STModel NativeSpaceTimeModel ∞ e e.source := by
    simpa only [e,extChartAt_source] using
      (contMDiffOn_extChartAt : ContMDiffOn STModel NativeSpaceTimeModel ∞
        (extChartAt STModel a) (chartAt SpaceTimeModel a).source)
  exact contMDiffOn_iff_contDiffOn.mp (ES.comp (hS.mono inter_subset_left) (fun _ h=>h.2))

theorem rest_mass_actual_native_section_reads_in_any_ambient_chart
    (s : SpaceModel→M) (B : MetricField M) (x : SpaceModel) (a : M)
    (hS : ContMDiffAt NativeSpaceModel STModel ∞ s x)
    (hx : s x∈(extChartAt STModel a).source) (i j : Ix3) :
    restMassActualNativeSpatialSectionPull s B x i j=
      restMassActualSpatialPullTwo ((extChartAt STModel a) ∘ s) (coordTensor B a) x i j := by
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
  have η : s=ᶠ[𝓝 x](e.symm ∘ f) :=
    (hS.continuousAt.eventually ((isOpen_extChartAt_source a).mem_nhds hx)).mono
      (fun w hw=>(e.left_inv hw).symm)
  have A := (hInv.hasMFDerivAt.comp x F.hasFDerivAt.hasMFDerivAt)
  have J := (A.congr_of_eventuallyEq η).mfderiv
  have val : e.symm (f x)=y := e.left_inv hx
  rw [rest_mass_actual_spatial_pull_two_reads_true_jacobian f (coordTensor B a) x F i j,chartB_physical]
  change B y (mfderiv NativeSpaceModel STModel s x (endUnitAxis i))
      (mfderiv NativeSpaceModel STModel s x (endUnitAxis j))=_
  rw [val,J]
  rfl

theorem rest_mass_actual_native_spatial_pull_smooth_plain
    (f : SpaceModel→SpaceTimeModel) (B : Cov2) (U : Set SpaceModel) (V : Set SpaceTimeModel)
    (OU : IsOpen U) (hF : ContDiffOn ℝ ∞ f U) (map : MapsTo f U V)
    (hB : ∀ i j,ContDiffOn ℝ ∞ (fun y=>B y i j) V) (i j : Ix3) :
    ContDiffOn ℝ ∞ (fun z=>restMassActualSpatialPullTwo f B z i j) U := by
  have D : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hF.fderiv_of_isOpen OU (by simp)
  have C (a : Ix4) (k : Ix3) : ContDiffOn ℝ ∞ (fun z=>fderiv ℝ f z (endUnitAxis k) a) U :=
    (axisRead a).contDiff.comp_contDiffOn (D.clm_apply contDiffOn_const)
  have E : ContDiffOn ℝ ∞
      (fun z=>∑ a : Ix4,∑ b : Ix4,B (f z) a b*(fderiv ℝ f z (endUnitAxis i) a*fderiv ℝ f z (endUnitAxis j) b)) U := by
    apply ContDiffOn.sum
    intro a _
    apply ContDiffOn.sum
    intro b _
    exact ((hB a b).comp hF map).mul ((C a i).mul (C b j))
  refine E.congr ?_
  intro x hx
  rw [rest_mass_actual_spatial_pull_two_reads_true_jacobian f B x
    (((hF x hx).contDiffAt (OU.mem_nhds hx)).differentiableAt (by simp)),chartB_eval]

#print axioms rest_mass_actual_native_section_true_written_Cinfty
#print axioms rest_mass_actual_native_section_reads_in_any_ambient_chart
#print axioms rest_mass_actual_native_spatial_pull_smooth_plain
end
end EMClassification.Tod3.RestHarmonic
