import GEODESIC_ACTUAL_STATIONARY_ACCELERATION_R4
import TOD2_REALIZATION_ACTUAL_MANIFOLD_CLOCK_OBSERVABLE_GEOMETRY_R4

/-! The original punctured Cartesian MP exterior is the actual open
submanifold of the four-axis ambient. Its native tangents are the
literal Euclidean columns, not a new identification supplied by hand. -/
namespace EMClassification.ConverseGlue
open Set TopologicalSpace Function Filter
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem actual_euclidean_open_subtype_forward_reads_the_original_value
    (U:Opens E) (p q:U) : extChartAt STModel p q=q.val := rfl

theorem actual_euclidean_open_subtype_inclusion_derivative_is_true_identity
    (U:Opens E) (p:U) (w:TVec p) :
    (show E from mfderiv STModel STModel (Subtype.val:U→E) p w)=w := by
  have f : (extChartAt STModel p:U→E)=Subtype.val := funext
    (actual_euclidean_open_subtype_forward_reads_the_original_value U p)
  have H : (mfderiv STModel STModel (extChartAt STModel p:U→E) p)=
      ContinuousLinearMap.id ℝ E := mfderiv_extChartAt_self (I:=STModel) (x:=p)
  rw [f] at H
  exact congrArg (fun D:E→L[ℝ]E=>D w) H

theorem actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns
    (U:Opens E) (p:U) (z:E) (hz:z∈(extChartAt STModel p).target) (w:E) :
    let e:=extChartAt STModel p
    (e.symm z).val=z∧(show E from mfderiv STModel STModel e.symm z w)=w := by
  intro e
  let q:=e.symm z
  have R : e q=z:=e.right_inv hz
  have qV : q.val=z := (actual_euclidean_open_subtype_forward_reads_the_original_value U p q).symm.trans R
  have qS : q∈e.source:=e.map_target hz
  have h₀ : chartForward p q w=w := actual_euclidean_open_subtype_inclusion_derivative_is_true_identity U q w
  have h := chartBackward_forward p q qS w
  rw [h₀] at h
  change mfderiv STModel STModel e.symm (e q) w=w at h
  rw [R] at h
  exact ⟨qV,h⟩

theorem actual_euclidean_open_subtype_scalar_axes_have_literal_directional_rows
    (U:Opens E) (p:U) (w:TVec p) (i:Ix4) :
    actualManifoldClockScalarDifferential (fun x:U=>axisRead i x.val) p w=axisRead i w := by
  have D : MDifferentiableAt STModel STModel (Subtype.val:U→E) p :=
    ((contMDiff_subtype_val (I:=STModel) (n:=∞) (U:=U)).contMDiffAt).mdifferentiableAt (by simp)
  have C : MDifferentiableAt STModel RModel (axisRead i) p.val :=
    mdifferentiableAt_iff_differentiableAt.mpr (axisRead i).differentiableAt
  have chain := mfderiv_comp_apply p C D w
  change (show ℝ from mfderiv STModel RModel ((axisRead i)∘(Subtype.val:U→E)) p w)=_ at chain
  change (show ℝ from mfderiv STModel RModel ((axisRead i)∘(Subtype.val:U→E)) p w)=_
  have scalar : (show E→L[ℝ]ℝ from mfderiv STModel RModel (axisRead i) p.val)=axisRead i := by
    rw [mfderiv_eq_fderiv,(axisRead i).fderiv]
  exact chain.trans (congrArg₂ (fun (L:E→L[ℝ]ℝ) (v:E)=>L v) scalar
    (actual_euclidean_open_subtype_inclusion_derivative_is_true_identity U p w))

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_euclidean_open_subtype_forward_reads_the_original_value
#print axioms EMClassification.ConverseGlue.actual_euclidean_open_subtype_inclusion_derivative_is_true_identity
#print axioms EMClassification.ConverseGlue.actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns
#print axioms EMClassification.ConverseGlue.actual_euclidean_open_subtype_scalar_axes_have_literal_directional_rows
