import C30RSeatEndsOriginalDoubleAxisCutHeight
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Set Filter Function Metric Topology
open scoped Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section

/-- Transverse entry of the two true boundary functions, uniformly for
arbitrarily unbalanced positive A and B. Along the two axes only the
closed-side inequalities are necessary. No directional compactness
argument on the open positive quadrant is used. -/
theorem opposite_transverse_prices_and_closed_original_axes_put_the_entire_nearby_open_positive_quadrant_in_both_true_strict_sides
    {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y](lo hi:ℝ×ℝ×Y→ℝ)
    (smooth:∀ᶠ z in 𝓝 0,DifferentiableAt ℝ lo z ∧ DifferentiableAt ℝ hi z ∧
       0<fderiv ℝ lo z (1,0,0) ∧ 0<fderiv ℝ hi z (0,1,0))
    (axes:∀ᶠ w:ℝ×Y in 𝓝 0,0<w.1→0≤lo (0,w.1,w.2) ∧ 0≤hi (w.1,0,w.2)):
    ∀ᶠ z:ℝ×ℝ×Y in 𝓝 0,0<z.1→0<z.2.1→0<lo z ∧ 0<hi z:=by
  obtain ⟨r,rp,rows⟩:=Metric.mem_nhds_iff.mp smooth
  obtain ⟨d,dp,face⟩:=Metric.mem_nhds_iff.mp axes
  have md:0<min r d:=lt_min rp dp
  filter_upwards [ball_mem_nhds (0:ℝ×ℝ×Y) md] with z hz
  intro A B
  rcases z with ⟨a,b,y⟩
  have hr:max ‖a‖ (max ‖b‖ ‖y‖)<min r d:=by simpa only [mem_ball_zero_iff,Prod.norm_def] using hz
  obtain ⟨ar,br,yr⟩:=show ‖a‖<min r d ∧ ‖b‖<min r d ∧ ‖y‖<min r d from
    ⟨(max_lt_iff.mp hr).1,(max_lt_iff.mp (max_lt_iff.mp hr).2)⟩
  have room(s t:ℝ)(hs:s∈Icc 0 a)(ht:t∈Icc 0 b):(s,t,y)∈ball (0:ℝ×ℝ×Y) r:=by
    rw [mem_ball_zero_iff,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs.1,abs_of_nonneg ht.1]
    have ar':a<r:=(le_abs_self a).trans_lt (ar.trans_le (min_le_left ..))
    have br':b<r:=(le_abs_self b).trans_lt (br.trans_le (min_le_left ..))
    exact max_lt (hs.2.trans_lt ar') (max_lt (ht.2.trans_lt br') (yr.trans_le (min_le_left ..)))
  have atA:∀s∈Icc (0:ℝ) a,HasDerivAt (fun s:ℝ=>lo (s,b,y)) (fderiv ℝ lo (s,b,y) (1,0,0)) s:=by
    intro s hs
    exact (rows (room s b hs (right_mem_Icc.mpr B.le))).1.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s (b,y)))
  have atB:∀t∈Icc (0:ℝ) b,HasDerivAt (fun t:ℝ=>hi (a,t,y)) (fderiv ℝ hi (a,t,y) (0,1,0)) t:=by
    intro t ht
    exact (rows (room a t (right_mem_Icc.mpr A.le) ht)).2.1.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t a).prodMk ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y)))
  have inc:StrictMonoOn (fun s:ℝ=>lo (s,b,y)) (Icc 0 a):=by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun s hs=>(atA s hs).continuousAt.continuousWithinAt)
    intro s hs;have h:=interior_subset hs;rw [(atA s h).deriv];exact (rows (room s b h (right_mem_Icc.mpr B.le))).2.2.1
  have up:StrictMonoOn (fun t:ℝ=>hi (a,t,y)) (Icc 0 b):=by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun t ht=>(atB t ht).continuousAt.continuousWithinAt)
    intro t ht;have h:=interior_subset ht;rw [(atB t h).deriv];exact (rows (room a t (right_mem_Icc.mpr A.le) h)).2.2.2
  have ax(s:ℝ)(sh:‖s‖<min r d):(s,y)∈ball (0:ℝ×Y) d:=by
    rw [mem_ball_zero_iff,Prod.norm_def];exact max_lt (sh.trans_le (min_le_right ..)) (yr.trans_le (min_le_right ..))
  exact ⟨((face (ax b br) B).1).trans_lt (inc (left_mem_Icc.mpr A.le) (right_mem_Icc.mpr A.le) A),
    ((face (ax a ar) A).2).trans_lt (up (left_mem_Icc.mpr B.le) (right_mem_Icc.mpr B.le) B)⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.opposite_transverse_prices_and_closed_original_axes_put_the_entire_nearby_open_positive_quadrant_in_both_true_strict_sides
