import TOD6_OTHER_END_ACTUAL_THE_FULL_PHYSICAL_BILINEAR_SCREEN_METRIC_OF_A_GENUINE_THREE_DIMENSIONAL_GENERATOR_CHART_IS_INDEPENDENT_OF_GENERATOR_TIME_BY_SINGLE_RADICAL_DERIVATIVE_AND_REAL_POLARIZATION_R3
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

theorem zero_true_quadratic_transport_only_on_the_open_ordinary_half_sheet_identifies_all_bilinear_screen_readings_with_the_original_corner_metric_including_the_endpoint
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r:ℝ) (B:ℝ→E→L[ℝ]E→L[ℝ]ℝ)
    (sym:∀t∈Icc 0 r,∀u v,B t u v=B t v u)
    (cont:∀u,ContinuousOn (fun t=>B t u u) (Icc 0 r))
    (der:∀t∈Ioo 0 r,∀u,HasDerivAt (fun s=>B s u u) 0 t):
    ∀t∈Icc 0 r,∀u v:E,B t u v=B 0 u v:=by
  intro t it
  have zt:(0:ℝ)∈Icc 0 r:=⟨le_rfl,it.1.trans it.2⟩
  have Q(w:E):B t w w=B 0 w w:=by
    let F:=fun s:ℝ=>(B s w w,(0:ℝ))
    have cf:ContinuousOn F (Icc 0 t):=((cont w).mono (fun s hs=>⟨hs.1,hs.2.trans it.2⟩)).prodMk continuousOn_const
    have df:∀s∈Ioo 0 t,HasDerivAt F (0:ℝ×ℝ) s:=by
      intro s hs
      exact (der s ⟨hs.1,hs.2.trans_le it.2⟩ w).prodMk (hasDerivAt_const s (0:ℝ))
    have e:=an_original_continuous_two_component_reading_with_zero_differential_only_on_the_open_segment_is_constant_also_at_both_endpoints F 0 t it.1 cf df
    exact congrArg Prod.fst e
  intro u v
  have pol(z:ℝ)(h:z∈Icc 0 r):B z (u+v) (u+v)=B z u u+2*B z u v+B z v v:=by
    simp only [map_add,add_apply]
    rw [sym z h v u];ring
  have equal:=Q (u+v)
  rw [pol t it,pol 0 zt,Q u,Q v] at equal
  linarith
end
end EMClassification
#print axioms EMClassification.zero_true_quadratic_transport_only_on_the_open_ordinary_half_sheet_identifies_all_bilinear_screen_readings_with_the_original_corner_metric_including_the_endpoint
