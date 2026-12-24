import Mathlib.Analysis.Calculus.Deriv.Slope
import GEODESIC_ACTUAL_LIFTED_ENDPOINT_JET
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem positive_real_derivative_through_zero_is_strictly_positive_on_an_entire_right_germ
    (f:ℝ→ℝ){a:ℝ}(d:HasDerivAt f a 0)(zero:f 0=0)(ha:0<a):
    ∀ᶠ t:ℝ in 𝓝[>] 0,0<f t:=by
  have lim:Tendsto (slope f 0) (𝓝[>] 0) (𝓝 a):=(hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp d.hasDerivWithinAt
  filter_upwards [lim.eventually (Ioi_mem_nhds ha),self_mem_nhdsWithin] with t s tp
  have h:(0:ℝ)<slope f 0 t:=s
  rw [slope_def_module,zero,sub_zero,sub_zero,smul_eq_mul] at h
  exact pos_of_mul_pos_right h (inv_nonneg.mpr (show (0:ℝ)<t from tp).le)

theorem two_smooth_graph_heights_with_strict_first_order_gap_separate_each_outgoing_tangent_curve_from_the_true_midpoint_on_its_own_full_right_germ
    (u l:SpaceModel→ℝ)(x:ℝ→SpaceModel)(t:ℝ→ℝ)(v:SpaceModel)(a:ℝ)(up:Bool)
    (u0:u 0=0)(l0:l 0=0)(x0:x 0=0)(t0:t 0=0)(du:DifferentiableAt ℝ u 0)(dl:DifferentiableAt ℝ l 0)
    (dx:HasDerivAt x v 0)(dt:HasDerivAt t a 0)(slope:a=if up then fderiv ℝ u 0 v else fderiv ℝ l 0 v)
    (strict:0<(fderiv ℝ u 0-fderiv ℝ l 0) v):
    ∀ᶠ r:ℝ in 𝓝[>] 0,0<u (x r)-l (x r) ∧
      (if up then (u (x r)+l (x r))/2<t r else t r<(u (x r)+l (x r))/2):=by
  have U:HasDerivAt (u∘x) (fderiv ℝ u 0 v) 0:=by
    have D:DifferentiableAt ℝ u (x 0):=x0.symm ▸ du
    simpa only [x0] using D.hasFDerivAt.comp_hasDerivAt 0 dx
  have L:HasDerivAt (l∘x) (fderiv ℝ l 0 v) 0:=by
    have D:DifferentiableAt ℝ l (x 0):=x0.symm ▸ dl
    simpa only [x0] using D.hasFDerivAt.comp_hasDerivAt 0 dx
  let d:=fun r=>u (x r)-l (x r)
  let m:=fun r=>(u (x r)+l (x r))/2
  have dz:d 0=0:=by simp only [d,x0,u0,l0,sub_zero]
  have mz:m 0=0:=by simp only [m,x0,u0,l0,zero_add,zero_div]
  have gap:=positive_real_derivative_through_zero_is_strictly_positive_on_an_entire_right_germ d (U.sub L) dz strict
  have dm:HasDerivAt m ((fderiv ℝ u 0 v+fderiv ℝ l 0 v)/2) 0:=(U.add L).div_const 2
  change 0<fderiv ℝ u 0 v-fderiv ℝ l 0 v at strict
  cases up
  · simp only [Bool.false_eq_true,ite_false] at slope ⊢
    have z:(fun r=>m r-t r) 0=0:=by simp only [mz,t0,sub_zero]
    have neg:=positive_real_derivative_through_zero_is_strictly_positive_on_an_entire_right_germ _ (dm.sub dt) z (by linarith only [slope,strict])
    filter_upwards [gap,neg] with r h k;exact ⟨h,sub_pos.mp k⟩
  · simp only [ite_true] at slope ⊢
    have z:(fun r=>t r-m r) 0=0:=by simp only [mz,t0,sub_zero]
    have pos:=positive_real_derivative_through_zero_is_strictly_positive_on_an_entire_right_germ _ (dt.sub dm) z (by linarith only [slope,strict])
    filter_upwards [gap,pos] with r h k;exact ⟨h,sub_pos.mp k⟩
end
end EMClassification
#print axioms EMClassification.two_smooth_graph_heights_with_strict_first_order_gap_separate_each_outgoing_tangent_curve_from_the_true_midpoint_on_its_own_full_right_germ
