import TOD6_OTHER_END_ACTUAL_TRUE_MOVING_CURVE_AND_LEGS_DIFFERENTIATE_THE_ORIGINAL_METRIC
import TOD6_OTHER_END_ACTUAL_SAME_NATIVE_SPATIAL_CHRISTOFFEL_IS_EXACTLY_METRIC_COMPATIBLE
open Set Filter Function
open scoped Topology BigOperators Matrix
namespace EMClassification
noncomputable section

/-- No change of metric: along a true native curve, the product rule
is precisely the sum of its two actual covariant derivatives. -/
theorem other_end_actual_true_curve_native_covariant_product_rule
    (h : SpatialCov2) (r u v : ℝ → SpaceModel) (t : ℝ) (dr du dv : SpaceModel)
    (hR : HasDerivAt r dr t) (hU : HasDerivAt u du t) (hV : HasDerivAt v dv t)
    (hh : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) (r t))
    (hinv : IsUnit (h (r t)).det)
    (hSym : ∀ᶠ y in 𝓝 (r t), ∀ a b, endMatrixPair (h y) a b = endMatrixPair (h y) b a) :
    HasDerivAt (fun z => endMatrixPair (h (r z)) (u z) (v z))
      (endMatrixPair (h (r t)) (du+normCutIntrinsicGamma h (r t) dr (u t)) (v t)+
        endMatrixPair (h (r t)) (u t) (dv+normCutIntrinsicGamma h (r t) dr (v t))) t := by
  have hJ := other_end_actual_true_moving_curve_metric_derivative_in_all_slots h r u v t dr du dv hR hU hV hh
  have hC := other_end_actual_same_native_metric_and_christoffel_are_exactly_compatible
    h (r t) hinv hh hSym dr (u t) (v t)
  rw [hC] at hJ
  have hA (a b c : SpaceModel) : endMatrixPair (h (r t)) (a+b) c =
      endMatrixPair (h (r t)) a c + endMatrixPair (h (r t)) b c := by
    simp_rw [←other_end_actual_cut_bilinear_written_reads_matrix]
    simp only [map_add,_root_.add_apply]
  have hB (a b c : SpaceModel) : endMatrixPair (h (r t)) a (b+c) =
      endMatrixPair (h (r t)) a b + endMatrixPair (h (r t)) a c := by
    simp_rw [←other_end_actual_cut_bilinear_written_reads_matrix]
    rw [map_add]
  rw [hA,hB]
  convert hJ using 1; ring

/-- A unit-speed physical arc has native Christoffel acceleration
orthogonal to its own velocity; no frozen metric at the center. -/
theorem other_end_actual_true_unit_arc_is_covariantly_orthogonal_to_own_acceleration
    (h : SpatialCov2) (c : ℝ → SpaceModel) (t : ℝ) (a : SpaceModel)
    (hR : HasDerivAt c (deriv c t) t) (ha : HasDerivAt (deriv c) a t)
    (hh : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) (c t))
    (hinv : IsUnit (h (c t)).det)
    (hSym : ∀ᶠ y in 𝓝 (c t), ∀ v w, endMatrixPair (h y) v w = endMatrixPair (h y) w v)
    (hUnit : ∀ᶠ s in 𝓝 t, endMatrixPair (h (c s)) (deriv c s) (deriv c s)=1) :
    endMatrixPair (h (c t))
      (a+normCutIntrinsicGamma h (c t) (deriv c t) (deriv c t)) (deriv c t)=0 := by
  have hd := other_end_actual_true_curve_native_covariant_product_rule
    h c (deriv c) (deriv c) t (deriv c t) a a hR ha ha hh hinv hSym
  have he := hd.deriv.symm.trans (show
    (fun s => endMatrixPair (h (c s)) (deriv c s) (deriv c s)) =ᶠ[𝓝 t] (fun _ => (1:ℝ)) from hUnit).deriv_eq
  rw [deriv_const,hSym.self_of_nhds (deriv c t)
    (a+normCutIntrinsicGamma h (c t) (deriv c t) (deriv c t))] at he
  linarith only [he]

end
end EMClassification
#print axioms EMClassification.other_end_actual_true_curve_native_covariant_product_rule
#print axioms EMClassification.other_end_actual_true_unit_arc_is_covariantly_orthogonal_to_own_acceleration
