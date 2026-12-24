import integration_tod3.RestActualNativeSectionAmbientFrame

/-! A single spacetime orientation induces one spatial sign at
each actual graph point. Even if a globally marked spatial chart
is not contained in a single ambient chart, its sign is locally
constant by the native determinant cocycle. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def restMassActualNativeSectionPointSign
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (s : SpaceModel→M) (x : SpaceModel) : ℝ :=
  let a := s x
  o.sign a (extChartAt STModel a a) *
    restMassActualDetOrientation (restMassActualNativeSectionAmbientFrame H s a x).det

theorem rest_mass_actual_native_section_frame_smooth_on_ambient_preimage
    (H : ClassificationInput (M:=M) (S:=S)) (s : SpaceModel→M) (D : Set SpaceModel) (Do : IsOpen D)
    (hS : ContMDiffOn NativeSpaceModel STModel ∞ s D) (a : M) (i j : Ix4) :
    ContDiffOn ℝ ∞ (fun z=>restMassActualNativeSectionAmbientFrame H s a z i j)
      (D∩s ⁻¹' (extChartAt STModel a).source) := by
  let e := extChartAt STModel a
  let U := D∩s ⁻¹' e.source
  let f := e ∘ s
  have Uo : IsOpen U := hS.continuousOn.isOpen_inter_preimage Do (isOpen_extChartAt_source a)
  have hF : ContDiffOn ℝ ∞ f U := rest_mass_actual_native_section_true_written_Cinfty s D a hS
  have DF : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hF.fderiv_of_isOpen Uo (by simp)
  refine Fin.cases ?_ (fun j=>?_) j
  · have J := rest_mass_actual_original_Killing_generator_smooth H a
    exact ((axisRead i).contDiff.comp_contDiffOn J).comp hF (fun _ hx=>e.map_source hx.2)
  · exact (axisRead i).contDiff.comp_contDiffOn (DF.clm_apply contDiffOn_const)

theorem rest_mass_actual_native_section_point_sign_local
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (s : SpaceModel→M) (D : Set SpaceModel) (Do : IsOpen D)
    (hS : ContMDiffOn NativeSpaceModel STModel ∞ s D) (maps : MapsTo s D H.outside)
    (x : SpaceModel) (hx : x∈D)
    (rank : (restMassActualNativeSectionAmbientFrame H s (s x) x).det≠0) :
    restMassActualNativeSectionPointSign H o s=ᶠ[𝓝 x]
      (fun _=>restMassActualNativeSectionPointSign H o s x) := by
  let a := s x
  let e := extChartAt STModel a
  let U := D∩s ⁻¹' e.source
  let f := e ∘ s
  let d := fun y=>(restMassActualNativeSectionAmbientFrame H s a y).det
  have Uo : IsOpen U := hS.continuousOn.isOpen_inter_preimage Do (isOpen_extChartAt_source a)
  have X : x∈U := ⟨hx,mem_extChartAt_source a⟩
  have hF : ContDiffOn ℝ ∞ f U := rest_mass_actual_native_section_true_written_Cinfty s D a hS
  have contF : ContinuousAt f x := (hF.continuousOn x X).continuousAt (Uo.mem_nhds X)
  have C : ContDiffOn ℝ ∞ d U :=
    actualMatrix_det_contDiffOn U (restMassActualNativeSectionAmbientFrame H s a)
      (rest_mass_actual_native_section_frame_smooth_on_ambient_preimage H s D Do hS a)
  have pD : ContinuousAt d x := (C.continuousOn x X).continuousAt (Uo.mem_nhds X)
  have S := rest_mass_actual_det_orientation_locally_constant d x pD rank
  have O : ∀ᶠ y in 𝓝 x,o.sign a (f y)=o.sign a (f x) := by
    have fh : e.symm (f x)∈H.outside := by
      change e.symm (e (s x))∈H.outside
      rw [e.left_inv X.2]
      exact maps hx
    exact contF.tendsto.eventually (orientationSign_germ H.actualOutside_isOpen o a _ (e.map_source X.2) fh)
  filter_upwards [Uo.eventually_mem X,O,S] with y hy OY SY
  have A := rest_mass_actual_native_section_induced_sign_independent H o s y (s y) a
    ((hS y hy.1).contMDiffAt (Do.mem_nhds hy.1)) (maps hy.1) (mem_extChartAt_source _) hy.2
  change restMassActualNativeSectionPointSign H o s y=restMassActualNativeSectionPointSign H o s x
  change restMassActualNativeSectionPointSign H o s y=o.sign a (f y)*restMassActualDetOrientation (d y) at A
  rw [A,OY]
  exact congrArg (fun s : ℝ =>o.sign a (f x)*s) SY

#print axioms rest_mass_actual_native_section_frame_smooth_on_ambient_preimage
#print axioms rest_mass_actual_native_section_point_sign_local
end
end EMClassification.Tod3.RestHarmonic
