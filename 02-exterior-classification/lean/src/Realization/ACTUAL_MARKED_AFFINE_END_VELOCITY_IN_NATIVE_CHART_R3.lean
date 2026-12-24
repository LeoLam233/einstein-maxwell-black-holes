
import TOD2_REALIZATION_ACTUAL_OPEN_CUT_ENDH_ENDK_IN_SAME_NATIVE_COORDINATES_R10
import TOD2_REALIZATION_ACTUAL_CONSTANT_TIME_NATIVE_SECOND_FUNDAMENTAL_STATIONARY_R4

/-! The actual original cut velocity is the transported affine
spatial column, obtained by the real local inverse of the open
physical Cartesian chart. -/
namespace EMClassification.ConverseGlue
open Set Function Filter Topology TopologicalSpace MPCenters
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1940000
local notation "E" => SpaceTimeModel
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M]

set_option backward.isDefEq.respectTransparency false in
theorem original_actual_affine_cartesian_cut_velocity_in_same_native_chart
    (U:Opens E) (f:U→M) (F:ContMDiff STModel STModel ∞ f)
    (J:U→E≃L[ℝ]E) (DJ:∀z,(J z).toContinuousLinearMap=mfderiv STModel STModel f z)
    (ι:SpaceModel→M) (τ:ℝ) (x:SpaceModel) (y:U)
    (Y:originalActualAffineCartesianTimeSlice τ x=y.val)
    (Bsame:∀ᶠ z in 𝓝 x,∃w:U,originalActualAffineCartesianTimeSlice τ z=w.val∧ι z=f w)
    (u:SpaceModel) :
    (mfderiv CutModel STModel ι x u:E)=J y (mpActualEuclideanAssembleSpatialCL u) := by
  let b:=originalActualAffineCartesianTimeSlice τ
  let a:=extChartAt STModel y
  let w:SpaceModel→U:=a.symm∘b
  have n : b x∈a.target:=by
    rw [show b x=y.val from Y,←actual_euclidean_open_subtype_forward_reads_the_original_value U y y]
    exact a.map_source (mem_extChartAt_source y)
  have C:ContDiff ℝ ∞ b:=contDiff_const.add mpActualEuclideanAssembleSpatialCL.contDiff
  have br : ∀ᶠ z in 𝓝 x,b z∈a.target:=C.continuous.continuousAt.eventually
    ((isOpen_extChartAt_target y).mem_nhds n)
  have we : ι=ᶠ[𝓝 x](f∘w):=by
    filter_upwards [Bsame,br] with z R Z
    obtain ⟨q,P,Q⟩:=R
    have E₀:w z=q:=Subtype.ext
      ((actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns U y (b z) Z 0).1.trans P)
    change ι z=f (w z)
    rw [E₀,Q]
  have wy:w x=y:=Subtype.ext
    ((actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns U y (b x) n 0).1.trans Y)
  have aD : MDifferentiableAt STModel STModel a.symm (b x):=
    ((contMDiffOn_extChartAt_symm (I:=STModel) (n:=∞) y).contMDiffAt
      ((isOpen_extChartAt_target y).mem_nhds n)).mdifferentiableAt (by simp)
  have bD : MDifferentiableAt CutModel STModel b x:=
    mdifferentiableAt_iff_differentiableAt.mpr (C.differentiable (by simp) x)
  have wD : MDifferentiableAt CutModel STModel w x:=aD.comp x bD
  have bd : (mfderiv CutModel STModel b x u:E)=mpActualEuclideanAssembleSpatialCL u:=by
    have d:HasFDerivAt b mpActualEuclideanAssembleSpatialCL x:=
      mpActualEuclideanAssembleSpatialCL.hasFDerivAt.const_add (τ • eAxis 0)
    exact congrArg (fun Z:SpaceModel→L[ℝ]E=>Z u) (mfderiv_eq_fderiv.trans d.fderiv)
  have wd : (mfderiv CutModel STModel w x u:E)=mpActualEuclideanAssembleSpatialCL u:=by
    exact (mfderiv_comp_apply x aD bD u).trans
      ((congrArg (fun v:E=>(mfderiv STModel STModel a.symm (b x) v:E)) bd).trans
        (actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns
          U y (b x) n (mpActualEuclideanAssembleSpatialCL u)).2)
  have fD:MDifferentiableAt STModel STModel f y:=F.contMDiffAt.mdifferentiableAt (by simp)
  have E₁ : (mfderiv CutModel STModel ι x u:E)=(mfderiv CutModel STModel (f∘w) x u:E):=
    congrArg (fun K:SpaceModel→L[ℝ]E=>K u) (we.mfderiv_eq (I:=CutModel) (I':=STModel))
  have E₂ : (mfderiv CutModel STModel (f∘w) x u:E)=
      (mfderiv STModel STModel f y (mfderiv CutModel STModel w x u):E):=
    mfderiv_comp_apply_of_eq x fD wD wy u
  have E₃ : (mfderiv STModel STModel f y (mfderiv CutModel STModel w x u):E)=
      J y (mfderiv CutModel STModel w x u):=
    congrArg (fun K:E→L[ℝ]E=>K (mfderiv CutModel STModel w x u)) (DJ y).symm
  exact E₁.trans (E₂.trans (E₃.trans (congrArg (fun a:E=>J y a) wd)))

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_affine_cartesian_cut_velocity_in_same_native_chart
