import TOD6_OTHER_END_ACTUAL_AN_IDENTITY_OR_CLOSED_PHYSICAL_CONSTRAINT_VERIFIED_ON_ONE_SELECTED_OPEN_EXTERIOR_SIDE_HOLDS_ON_THE_CLOSURE_OF_THAT_SAME_SIDE_ON_ONE_FIXED_ORIGINAL_NEIGHBORHOOD_R3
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

theorem both_ends_of_each_strict_vertical_interval_in_an_actual_open_side_lie_in_the_closure_of_that_very_side_on_a_single_neighborhood_even_when_the_interval_collapses_at_the_central_corner
    {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y] (x:X) (v:ℝ) (F:X×ℝ→Y) (g h:X→ℝ) (S:Set Y)
    (g0:g x=v) (h0:h x=v) (cg:ContinuousAt g x) (ch:ContinuousAt h x)
    (room:∀ᶠ a in 𝓝 (x,v),ContinuousAt F a ∧ (g a.1<a.2→a.2<h a.1→F a∈S)):
    ∀ᶠ y in 𝓝 x,g y<h y→F (y,g y)∈closure S ∧ F (y,h y)∈closure S:=by
  have t₁:Tendsto (fun y:X=>(y,g y)) (𝓝 x) (𝓝 (x,v)):=by simpa only [g0,id_eq] using (continuousAt_id.prodMk cg).tendsto
  have t₂:Tendsto (fun y:X=>(y,h y)) (𝓝 x) (𝓝 (x,v)):=by simpa only [h0,id_eq] using (continuousAt_id.prodMk ch).tendsto
  obtain ⟨U,stat,openU,memU⟩:=mem_nhds_iff.mp room
  filter_upwards [t₁.eventually (openU.mem_nhds memU),t₂.eventually (openU.mem_nhds memU)] with y yl yr
  intro gap
  have cl:closure (Ioo (g y) (h y))=Icc (g y) (h y):=closure_Ioo gap.ne
  have hit(s:ℝ)(inside:s∈Icc (g y) (h y))(atU:(y,s)∈U):F (y,s)∈closure S:=by
    let V:=Ioo (g y) (h y)
    have w:s∈closure V:=cl.symm ▸ inside
    have : NeBot (𝓝[V] s):=mem_closure_iff_nhdsWithin_neBot.mp w
    have c:Tendsto (fun u:ℝ=>(y,u)) (𝓝 s) (𝓝 (y,s)):=(continuous_const.prodMk continuous_id).tendsto s
    have near:∀ᶠ u in 𝓝[V] s,(y,u)∈U:=mem_nhdsWithin_of_mem_nhds (c.eventually (openU.mem_nhds atU))
    have cc:Tendsto (fun u:ℝ=>F (y,u)) (𝓝[V] s) (𝓝 (F (y,s))):=((stat atU).1.tendsto.comp c).mono_left nhdsWithin_le_nhds
    apply isClosed_closure.mem_of_tendsto cc
    filter_upwards [near,self_mem_nhdsWithin] with u ok okV
    exact subset_closure ((stat ok).2 okV.1 okV.2)
  exact ⟨hit (g y) ⟨le_rfl,gap.le⟩ yl,hit (h y) ⟨gap.le,le_rfl⟩ yr⟩
end
end EMClassification
#print axioms EMClassification.both_ends_of_each_strict_vertical_interval_in_an_actual_open_side_lie_in_the_closure_of_that_very_side_on_a_single_neighborhood_even_when_the_interval_collapses_at_the_central_corner
