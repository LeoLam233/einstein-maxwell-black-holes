import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4
import TOD6_HORIZON_GENERATOR_ACTUAL_TUBE_RADIAL_PARALLEL_FACTOR
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Equality on the closed physical arc already pays the tangent
identity, including the initial and final velocity: no two-sided
extension of the graph containment is added at either endpoint. -/
theorem other_end_actual_a_closed_graph_arc_pays_the_true_endpoint_velocities
    (P:SpaceTimeModel →L[ℝ] SpaceModel) (X:SpaceModel→SpaceTimeModel)
    (c:ℝ→GeodesicState)
    (hc:∀ t∈Icc (0:ℝ) 1,HasDerivAt (fun s:ℝ => (c s).1) (c t).2 t)
    (hX:∀ t∈Icc (0:ℝ) 1,DifferentiableAt ℝ X (P (c t).1))
    (hGraph:∀ t∈Icc (0:ℝ) 1,(c t).1=X (P (c t).1)) :
    ∀ t∈Icc (0:ℝ) 1, fderiv ℝ X (P (c t).1) (P (c t).2)=(c t).2 := by
  intro t ht
  have hQ : HasDerivAt (fun s:ℝ => P (c s).1) (P (c t).2) t :=
    P.hasFDerivAt.comp_hasDerivAt t (hc t ht)
  have hz := (hX t ht).hasFDerivAt.comp_hasDerivAt t hQ
  have hh : HasDerivWithinAt (fun s:ℝ => (c s).1)
      (fderiv ℝ X (P (c t).1) (P (c t).2)) (Icc (0:ℝ) 1) t :=
    hz.hasDerivWithinAt.congr hGraph (hGraph t ht)
  have hU := uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) t ht
  exact (hh.derivWithin hU).symm.trans ((hc t ht).hasDerivWithinAt.derivWithin hU)

/-- Restrict the actual pullback derivative to this same arc: the
scalar recurrence is evaluated on its measured affine velocity. -/
theorem other_end_actual_recurrent_sheet_normal_has_the_induced_native_covariant_time_derivative
    (G:Cov2) (P:SpaceTimeModel →L[ℝ] SpaceModel) (X:SpaceModel→SpaceTimeModel)
    (k:SpaceTimeModel→SpaceTimeModel) (η:SpaceModel→SpaceModel→L[ℝ]ℝ) (c:ℝ→GeodesicState)
    (hc:∀ t∈Icc (0:ℝ) 1,HasDerivAt (fun s:ℝ => (c s).1) (c t).2 t)
    (hX:∀ t∈Icc (0:ℝ) 1,DifferentiableAt ℝ X (P (c t).1))
    (hk:∀ t∈Icc (0:ℝ) 1,DifferentiableAt ℝ k (X (P (c t).1)))
    (hGraph:∀ t∈Icc (0:ℝ) 1,(c t).1=X (P (c t).1))
    (hRec:∀ t∈Icc (0:ℝ) 1,∀ a, normCutPullNabla G X (k ∘ X) (P (c t).1) a=
      η (P (c t).1) a • k (X (P (c t).1))) :
    ∀ t∈Icc (0:ℝ) 1,CovDerivAt G c (fun s:ℝ => k (c s).1)
      (η (P (c t).1) (P (c t).2) • k (c t).1) t := by
  have hv := other_end_actual_a_closed_graph_arc_pays_the_true_endpoint_velocities P X c hc hX hGraph
  intro t ht
  have hg := hGraph t ht
  have hd : DifferentiableAt ℝ k (c t).1 := hg.symm ▸ hk t ht
  have h := hRec t ht (P (c t).2)
  rw [normCutPullNabla,fderiv_comp _ (hk t ht) (hX t ht),ContinuousLinearMap.comp_apply,hv t ht,Function.comp_apply,←hg] at h
  change HasDerivAt (fun s:ℝ => k (c s).1)
    (η (P (c t).1) (P (c t).2) • k (c t).1-chartGamma G (c t).1 (c t).2 (k (c t).1)) t
  rw [←eq_sub_of_add_eq h]
  exact hd.hasFDerivAt.comp_hasDerivAt t (hc t ht)

end
end EMClassification
#print axioms EMClassification.other_end_actual_a_closed_graph_arc_pays_the_true_endpoint_velocities
#print axioms EMClassification.other_end_actual_recurrent_sheet_normal_has_the_induced_native_covariant_time_derivative
