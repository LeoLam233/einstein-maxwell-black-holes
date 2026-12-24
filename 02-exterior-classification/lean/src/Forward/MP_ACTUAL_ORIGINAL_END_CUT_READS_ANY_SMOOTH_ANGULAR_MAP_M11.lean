import TOD2_REALIZATION_MP_ACTUAL_NATIVE_ANGULAR_COULOMB_DENSITY_R10
import TOD2_REALIZATION_ACTUAL_COORDINATE_SPHERE_FLUX_FROM_SAME_NATIVE_CHART_R9

/-! The original cutoff sphere may have a nonconstant stationary clock,
and its positive spatial frame may be a large boost. Registering its
angular values determines the two physical tangent columns and hence
the literal target flux. No bound comparing the spatial chart to Id
is used by this read. -/
namespace EMClassification.MPCenters
open Set Function Filter Topology ConverseGlue Tod3.ChartCovariance
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1570000
local notation "E" => SpaceTimeModel
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M]

theorem mp_actual_original_nonconstant_clock_marking_reads_true_angular_integral
    (O:Set E) (o:IsOpen O) (j:E→M) (js:ContMDiffOn STModel STModel ∞ j O)
    (B:MetricField M) (A:Cov2)
    (read:∀z∈O,∀u v:E,B (j z) (mfderiv STModel STModel j z u) (mfderiv STModel STModel j z v)=chartB A z u v)
    (ι:SpaceModel→M) (r:ℝ) (f:E→E) (fs:ContDiff ℝ ∞ f) (s:ℝ)
    (inside:∀θ φ,f (actualAngularParameters θ φ s)∈O)
    (marked:∀θ φ,ι (r • angularDirection θ φ)=j (f (actualAngularParameters θ φ s))) :
    coordinateSphereFlux B ι r=(4*Real.pi)⁻¹*(∫ θ in (0:ℝ)..Real.pi,∫ φ in (0:ℝ)..2*Real.pi,
      actualCoordinatePull f A (actualAngularParameters θ φ s) 1 2) := by
  unfold coordinateSphereFlux
  apply congrArg (fun y:ℝ=>(4*Real.pi)⁻¹*y)
  apply intervalIntegral.integral_congr
  intro θ _
  apply intervalIntegral.integral_congr
  intro φ _
  let w:=actualAngularParameters θ φ s
  let hθ:=fun y:ℝ=>f (actualAngularParameters y φ s)
  let hφ:=fun y:ℝ=>f (actualAngularParameters θ y s)
  have aθ:(fun y:ℝ=>ι (r • angularDirection y φ))=j∘hθ:=funext fun y=>marked y φ
  have aφ:(fun y:ℝ=>ι (r • angularDirection θ y))=j∘hφ:=funext fun y=>marked θ y
  have line (x:ℝ) (u:E):HasDerivAt (fun t:ℝ=>w+(t-x) • u) u x:=by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id x).sub_const x).smul_const u).const_add w
  have eθ:(fun y:ℝ=>actualAngularParameters y φ s)=(fun t:ℝ=>w+(t-θ) • eAxis 1):=by
    funext t
    rw [(original_actual_angular_parameters_three_axis_shifts θ φ s (t-θ)).1]
    congr 1
    ring
  have eφ:(fun y:ℝ=>actualAngularParameters θ y s)=(fun t:ℝ=>w+(t-φ) • eAxis 2):=by
    funext t
    rw [(original_actual_angular_parameters_three_axis_shifts θ φ s (t-φ)).2.1]
    congr 1
    ring
  have dθ:HasDerivAt hθ (fderiv ℝ f w (eAxis 1)) θ:=
    (fs.differentiable (by simp) w).hasFDerivAt.comp_hasDerivAt_of_eq θ
      (eθ.symm ▸ line θ (eAxis 1)) rfl
  have dφ:HasDerivAt hφ (fderiv ℝ f w (eAxis 2)) φ:=
    (fs.differentiable (by simp) w).hasFDerivAt.comp_hasDerivAt_of_eq φ
      (eφ.symm ▸ line φ (eAxis 2)) rfl
  have v (t:ℝ) (h:ℝ→E) (u:E) (dt:HasDerivAt h u t) (X:h t∈O):
      (velocity (j∘h) t:E)=mfderiv STModel STModel j (h t) u:=by
    have mh:MDifferentiableAt RModel STModel h t:=mdifferentiableAt_iff_differentiableAt.mpr dt.differentiableAt
    have mj:MDifferentiableAt STModel STModel j (h t):=(js.contMDiffAt (o.mem_nhds X)).mdifferentiableAt (by simp)
    have eq:(mfderiv RModel STModel h t (1:ℝ):E)=u:=by
      rw [mfderiv_eq_fderiv]
      exact (congrArg (fun v:ℝ→L[ℝ]E=>v 1) dt.hasFDerivAt.fderiv).trans (ContinuousLinearMap.toSpanSingleton_apply_one ℝ _)
    exact (mfderiv_comp_apply t mj mh (1:ℝ)).trans (congrArg (fun v:E=>(mfderiv STModel STModel j (h t) v:E)) eq)
  change B ((fun y=>ι (r • angularDirection y φ)) θ) (velocity (fun y=>ι (r • angularDirection y φ)) θ)
    (velocity (fun y=>ι (r • angularDirection θ y)) φ)=_
  rw [aθ,aφ,v θ hθ _ dθ (inside θ φ),v φ hφ _ dφ (inside θ φ)]
  exact (read (f w) (inside θ φ) (fderiv ℝ f w (eAxis 1)) (fderiv ℝ f w (eAxis 2))).trans
    (mp_actual_angular_coordinate_pull_two_rows_in_true_columns A f fs w 1 2).symm

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_nonconstant_clock_marking_reads_true_angular_integral
