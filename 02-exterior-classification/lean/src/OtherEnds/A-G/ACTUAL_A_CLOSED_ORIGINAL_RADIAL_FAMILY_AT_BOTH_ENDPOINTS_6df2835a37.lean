import TOD6_HORIZON_GENERATOR_ACTUAL_FIXED_SCREEN_RAY_LONGITUDINAL_R2
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Equality of the *values* on one closed original radial flight
suffices even at r=0,1: a genuine extension agreeing outside the segment
is not presumed for this comparison. -/
theorem other_end_actual_closed_radial_geodesic_values_determine_the_true_radial_covariant_screen_derivative
    (G:Cov2) {O:Set SpaceTimeModel} (j K:ℝ×ℝ→SpaceTimeModel) (s t:ℝ) (ht:t∈Icc (0:ℝ) 1)
    (hj:DifferentiableAt ℝ j (s,t)) (hK:DifferentiableAt ℝ K (s,t))
    (c:ℝ→GeodesicState) (V:ℝ→SpaceTimeModel)
    (hc:TrueGeodesicArc G O c (Icc (0:ℝ) 1)) (hV:ParallelAlong G c V)
    (hSame:∀ r∈Icc (0:ℝ) 1,(c r).1=j (s,r) ∧ V r=K (s,r)) :
    normCutPullNabla G j K (s,t) (0,1)=0 := by
  have hE : HasDerivAt (fun r:ℝ => (s,r)) ((0,1):ℝ×ℝ) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id' t)
  have hU := uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) t ht
  have hX : HasDerivWithinAt (fun r:ℝ => (c r).1)
      (fderiv ℝ j (s,t) (0,1)) (Icc (0:ℝ) 1) t :=
    (hj.hasFDerivAt.comp_hasDerivAt t hE).hasDerivWithinAt.congr (fun r hr => (hSame r hr).1) (hSame t ht).1
  have hW : HasDerivWithinAt V (fderiv ℝ K (s,t) (0,1)) (Icc (0:ℝ) 1) t :=
    (hK.hasFDerivAt.comp_hasDerivAt t hE).hasDerivWithinAt.congr (fun r hr => (hSame r hr).2) (hSame t ht).2
  have hVel : fderiv ℝ j (s,t) (0,1)=(c t).2 :=
    (hX.derivWithin hU).symm.trans ((hc.position_jet ht).hasDerivWithinAt.derivWithin hU)
  have hVt : HasDerivAt V (0-chartGamma G (c t).1 (c t).2 (V t)) t := hV t ht
  have hPt := (hW.derivWithin hU).symm.trans (hVt.hasDerivWithinAt.derivWithin hU)
  rw [normCutPullNabla,hPt,hVel,←(hSame t ht).1,←(hSame t ht).2,sub_add_cancel]

end
end EMClassification
#print axioms EMClassification.other_end_actual_closed_radial_geodesic_values_determine_the_true_radial_covariant_screen_derivative
