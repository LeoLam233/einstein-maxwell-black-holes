import C30RTod5TheActualOriginalStationarySectionPaysTheSpacelikeMeridianSquareInItsOwnRealRegularFiniteWriterR4

namespace EMClassification.Tod4
open Set Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
variable {M:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]

/-- The determinant of the actually pulled physical Lorentz tensor
certifies the rank of its own original four-dimensional writer.
A separate differentiable inverse is not needed for this rank. -/
theorem c30rTod5_the_same_actual_physical_spacetime_writer_has_full_native_rank_from_its_own_nondegenerate_lorentz_pull
    (G:MetricField M)(X:E→M)(z:E)
    (d:IsUnit (restMassActualNativeSpacetimeTensorPull X G z).det):
    Function.Bijective (mfderiv NativeSpaceTimeModel STModel X z):=by
  let L:=mfderiv NativeSpaceTimeModel STModel X z
  let B:=restMassActualNativeSpacetimeTensorPull X G
  have h(i:Ix4)(w:E)(ker:L w=0):(B z *ᵥ w.ofLp) i=0:=by
    have eq:=c30rTod5_the_native_four_tensor_of_the_actual_physical_writer_pairs_every_original_tangent X G z (eAxis i) w
    change chartB B z (eAxis i) w=G (X z) (L (eAxis i)) (L w) at eq
    rw [ker,ContinuousLinearMap.map_zero] at eq
    simpa [chartB_eval,eAxis,Matrix.mulVec,dotProduct,eq_comm] using eq
  have inj:Function.Injective L:=by
    intro u v uv
    let w:=u-v
    have hw:L w=0:=by rw [show w=u-v from rfl,map_sub,uv,sub_self]
    have o:B z *ᵥ w.ofLp=0:=funext (fun i=>h i w hw)
    have eq:((B z)⁻¹) *ᵥ (B z *ᵥ w.ofLp)=((B z)⁻¹) *ᵥ (0:(Ix4→ℝ)):=congrArg (fun v=>((B z)⁻¹) *ᵥ v) o
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul (B z) d,Matrix.one_mulVec,Matrix.mulVec_zero] at eq
    have z0:w=0:=by
      apply PiLp.ext
      intro i
      exact congrFun eq i
    exact sub_eq_zero.mp z0
  exact ⟨inj,(LinearMap.injective_iff_surjective (f:=L.toLinearMap)).mp inj⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_physical_spacetime_writer_has_full_native_rank_from_its_own_nondegenerate_lorentz_pull
