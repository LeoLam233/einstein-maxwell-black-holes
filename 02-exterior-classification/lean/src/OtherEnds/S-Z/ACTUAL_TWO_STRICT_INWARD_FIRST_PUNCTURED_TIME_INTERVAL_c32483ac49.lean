import CHRONOLOGY_ACTUAL_TILTED_DATA_R2
import DOC_ORIGINAL_STATIONARY_CHRONOLOGY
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

theorem a_true_scalar_curve_with_positive_derivative_at_its_zero_is_positive_on_a_right_neighborhood
    (f:ℝ→ℝ) (v:ℝ) (f0:f 0=0) (d:HasDerivAt f v 0) (pos:0<v):
    ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),0<f t:=by
  have sub:𝓝[>] (0:ℝ)≤𝓝[≠] (0:ℝ):=nhdsWithin_mono _ (fun t (h:0<t)=>h.ne')
  have good:∀ᶠ t in 𝓝[>] (0:ℝ),0<slope f 0 t:=(d.tendsto_slope.mono_left sub).eventually (Ioi_mem_nhds pos)
  filter_upwards [good,self_mem_nhdsWithin] with t h u
  have a:0<t:=u
  have sc:t*slope f 0 t=f t:=by
    rw [slope_def_module,f0,sub_zero,sub_zero,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ a.ne',one_mul]
  exact sc ▸ mul_pos a h

theorem a_genuine_curve_with_strictly_inward_differential_for_each_of_two_physical_wall_heights_enters_the_selected_open_wedge_of_those_very_walls_for_all_short_positive_times
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (lo hi:E→ℝ) (U:ℝ→ℝ×E) (v:ℝ×E)
    (l0:lo 0=0) (h0:hi 0=0) (u0:U 0=0) (ld:DifferentiableAt ℝ lo 0) (hd:DifferentiableAt ℝ hi 0)
    (jet:HasDerivAt U v 0) (intoLo:0<v.1-fderiv ℝ lo 0 v.2) (intoHi:0<fderiv ℝ hi 0 v.2-v.1):
    ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),lo (U t).2<(U t).1 ∧ (U t).1<hi (U t).2:=by
  have T:HasDerivAt (fun t=>(U t).1) v.1 0:=(ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt 0 jet
  have X:HasDerivAt (fun t=>(U t).2) v.2 0:=(ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt 0 jet
  have x0:(U 0).2=0:=by rw [u0];rfl
  have ld':HasFDerivAt lo (fderiv ℝ lo 0) (U 0).2:=x0.symm ▸ ld.hasFDerivAt
  have hd':HasFDerivAt hi (fderiv ℝ hi 0) (U 0).2:=x0.symm ▸ hd.hasFDerivAt
  let f:=fun t=>(U t).1-lo (U t).2
  let g:=fun t=>hi (U t).2-(U t).1
  have d₁:HasDerivAt f (v.1-fderiv ℝ lo 0 v.2) 0:=T.sub (ld'.comp_hasDerivAt 0 X)
  have d₂:HasDerivAt g (fderiv ℝ hi 0 v.2-v.1) 0:=(hd'.comp_hasDerivAt 0 X).sub T
  have f0:f 0=0:=by change (U 0).1-lo (U 0).2=0;rw [u0];simp [l0]
  have g0:g 0=0:=by change hi (U 0).2-(U 0).1=0;rw [u0];simp [h0]
  filter_upwards [a_true_scalar_curve_with_positive_derivative_at_its_zero_is_positive_on_a_right_neighborhood f _ f0 d₁ intoLo,a_true_scalar_curve_with_positive_derivative_at_its_zero_is_positive_on_a_right_neighborhood g _ g0 d₂ intoHi] with t a b
  exact ⟨sub_pos.mp a,sub_pos.mp b⟩
end
end EMClassification
#print axioms EMClassification.a_genuine_curve_with_strictly_inward_differential_for_each_of_two_physical_wall_heights_enters_the_selected_open_wedge_of_those_very_walls_for_all_short_positive_times
