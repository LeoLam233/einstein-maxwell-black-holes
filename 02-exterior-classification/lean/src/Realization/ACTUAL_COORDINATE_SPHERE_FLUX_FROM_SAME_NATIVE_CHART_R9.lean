import TOD2_REALIZATION_ACTUAL_ANGULAR_HOMOTOPY_TRUE_WRITTEN_MAP_R8
import CLASSIFICATION_TARGET_G_R2

/-! Transport both genuine colatitude and azimuth velocities of
the literal target flux through a single physical Cartesian chart. -/
namespace EMClassification.ConverseGlue
open Set Filter Function Topology TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
local notation "E" => SpaceTimeModel
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M]

theorem original_same_native_coordinate_sphere_flux_reads_both_actual_angular_columns
    (D:Set E) (Do:IsOpen D) (f:E→M) (F:ContMDiffOn STModel STModel ∞ f D)
    (B:MetricField M) (A:Cov2)
    (T:∀z∈D,∀u v:E,B (f z) (mfderiv STModel STModel f z u) (mfderiv STModel STModel f z v)=chartB A z u v)
    (ι:SpaceModel→M) (r:ℝ) (c:SpaceModel)
    (inside:∀θ φ,actualSphereHomotopySpatialInclusion (c+r • angularDirection θ φ)∈D)
    (marked:∀θ φ,ι (r • angularDirection θ φ)=
      f (actualSphereHomotopySpatialInclusion (c+r • angularDirection θ φ))) :
    coordinateSphereFlux B ι r=(4*Real.pi)⁻¹*(∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,
      chartB A (actualSphereHomotopySpatialInclusion (c+r • angularDirection θ φ))
        (actualSphereHomotopySpatialInclusion (r • actualAngularThetaColumn θ φ))
        (actualSphereHomotopySpatialInclusion (r • actualAngularPhiColumn θ φ))) := by
  unfold coordinateSphereFlux
  apply congrArg (fun u:ℝ=>(4*Real.pi)⁻¹*u)
  apply intervalIntegral.integral_congr
  intro θ _
  apply intervalIntegral.integral_congr
  intro φ _
  let L:=actualSphereHomotopySpatialInclusion
  let x:=L (c+r • angularDirection θ φ)
  let hθ:=fun s:ℝ=>L (c+r • angularDirection s φ)
  let hφ:=fun s:ℝ=>L (c+r • angularDirection θ s)
  have eθ : (fun s=>ι (r • angularDirection s φ))=f∘hθ:=funext (fun s=>marked s φ)
  have eφ : (fun s=>ι (r • angularDirection θ s))=f∘hφ:=funext (fun s=>marked θ s)
  have G:=original_actual_coordinate_sphere_two_angular_derivatives θ φ
  have Dθ : HasDerivAt hθ (L (r • actualAngularThetaColumn θ φ)) θ:=
    L.hasFDerivAt.comp_hasDerivAt θ ((G.1.const_smul r).const_add c)
  have Dφ : HasDerivAt hφ (L (r • actualAngularPhiColumn θ φ)) φ:=
    L.hasFDerivAt.comp_hasDerivAt φ ((G.2.const_smul r).const_add c)
  have mθ : MDifferentiableAt RModel STModel hθ θ:=
    mdifferentiableAt_iff_differentiableAt.mpr Dθ.differentiableAt
  have mφ : MDifferentiableAt RModel STModel hφ φ:=
    mdifferentiableAt_iff_differentiableAt.mpr Dφ.differentiableAt
  have Fs : MDifferentiableAt STModel STModel f x:=
    (F.contMDiffAt (Do.mem_nhds (inside θ φ))).mdifferentiableAt (by simp)
  have vθ : (velocity (f∘hθ) θ:E)=mfderiv STModel STModel f x (L (r • actualAngularThetaColumn θ φ)):=by
    have R : (mfderiv RModel STModel hθ θ (1:ℝ):E)=L (r • actualAngularThetaColumn θ φ):=by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ hθ θ (1:ℝ)=L (r • actualAngularThetaColumn θ φ)
      exact (congrArg (fun K:ℝ→L[ℝ]E=>K 1) Dθ.hasFDerivAt.fderiv).trans
        (ContinuousLinearMap.toSpanSingleton_apply_one ℝ _)
    exact (mfderiv_comp_apply θ Fs mθ (1:ℝ)).trans
      (congrArg (fun y:E=>(mfderiv STModel STModel f x y:E)) R)
  have vφ : (velocity (f∘hφ) φ:E)=mfderiv STModel STModel f x (L (r • actualAngularPhiColumn θ φ)):=by
    have R : (mfderiv RModel STModel hφ φ (1:ℝ):E)=L (r • actualAngularPhiColumn θ φ):=by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ hφ φ (1:ℝ)=L (r • actualAngularPhiColumn θ φ)
      exact (congrArg (fun K:ℝ→L[ℝ]E=>K 1) Dφ.hasFDerivAt.fderiv).trans
        (ContinuousLinearMap.toSpanSingleton_apply_one ℝ _)
    exact (mfderiv_comp_apply φ Fs mφ (1:ℝ)).trans
      (congrArg (fun y:E=>(mfderiv STModel STModel f x y:E)) R)
  change B ((fun s=>ι (r • angularDirection s φ)) θ)
     (velocity (fun s=>ι (r • angularDirection s φ)) θ)
     (velocity (fun s=>ι (r • angularDirection θ s)) φ)=_
  rw [eθ,eφ,vθ,vφ]
  exact T x (inside θ φ) _ _

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_same_native_coordinate_sphere_flux_reads_both_actual_angular_columns
