import TOD6_OTHER_END_ACTUAL_THE_SAME_ACTUAL_ALREADY_GIVEN_LOCAL_INVERSE_OF_AN_ALL_ORDERS_MAP_REGAINS_ALL_ORDERS_AT_ANY_POINT_WHERE_THE_TWO_REAL_MAPS_HAVE_MUTUAL_INVERSE_GERMS_R2
import TOD6_OTHER_END_ACTUAL_C30R_OVERLAPS_OF_TRUE_ORDINARY_ANGULAR_CHARTS_OF_ONE_SELECTED_EDGE_ARE_SMOOTH_BECAUSE_EACH_PHYSICAL_INVERSE_GIVES_THE_SAME_LOCAL_SECTION_AND_THE_NEXT_READER_IS_THE_ORIGINAL_SPACETIME_READER_R3
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_NATIVE_EDGE_SECTION_INTO_ORIGINAL_SPACETIME_IS_SMOOTH_IN_ITS_OWN_CENTERED_ANGULAR_ATLAS_R5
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

/-- Infinite order at each centre and one open differentiability interval
for each specified writer suffice for full all-orders regularity everywhere.
In particular no false inference that a smooth-at-a-point germ has a
neighbourhood on which all infinitely many orders hold is used. -/
theorem the_native_writers_of_one_physical_label_surface_are_smooth_throughout_every_centered_screen_when_the_true_writers_are_smooth_at_their_own_centres_and_once_differentiable_on_their_own_full_targets
    {E X:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E][TopologicalSpace X]
    (q:X→M)(e:X→OpenPartialHomeomorph X E)(R:X→M→E)
    (cent:∀x,x∈(e x).source)
    (reads:∀i x,x∈(e i).source→e i x=R i (q x) ∧ ContMDiffAt STModel 𝓘(ℝ,E) ∞ (R i) (q x))
    (base:∀x,ContMDiffAt 𝓘(ℝ,E) STModel ∞ (q∘(e x).symm) (e x x))
    (once:∀i y,y∈(e i).target→ContMDiffAt 𝓘(ℝ,E) STModel 1 (q∘(e i).symm) y):
    ∀i y,y∈(e i).target→ContMDiffAt 𝓘(ℝ,E) STModel ∞ (q∘(e i).symm) y:=by
  intro i y hy
  let c:=e i;let x:=c.symm y;let d:=e x
  let T:=c.symm.trans d
  have yin:y∈T.source:=⟨hy,cent x⟩
  have X:T y=d x:=rfl
  have dx:d.symm (T y)=x:=d.left_inv (cent x)
  have aT:∀ᶠ u in 𝓝 y,u∈T.source:=T.open_source.eventually_mem yin
  have bT:∀ᶠ v in 𝓝 (T y),v∈T.target:=T.open_target.eventually_mem (T.map_source yin)
  have read:T=ᶠ[𝓝 y] R x ∘ (q∘c.symm):=
    aT.mono (fun u h=>(reads x (c.symm u) h.2).1)
  have a:ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) 1 (R x∘(q∘c.symm)) y:=
    ((reads x _ (cent x)).2.of_le (by simp)).comp y (once i y hy)
  have db:DifferentiableAt ℝ T y:=
    ((contMDiffAt_iff_contDiffAt.mp a).congr_of_eventuallyEq read).differentiableAt (by simp)
  have write:T.symm=ᶠ[𝓝 (T y)] R i ∘ (q∘d.symm):=
    bT.mono (fun u h=>(reads i (d.symm u) h.2).1)
  have src:d.symm (T y)∈c.source:=dx.symm ▸ c.map_target hy
  have s0:ContMDiffAt 𝓘(ℝ,E) STModel ∞ (q∘d.symm) (T y):=base x
  have ss:ContDiffAt ℝ ∞ T.symm (T y):=
    (contMDiffAt_iff_contDiffAt.mp (((reads i _ src).2).comp (T y) s0)).congr_of_eventuallyEq write
  have b:T∘T.symm=ᶠ[𝓝 (T y)] id:=bT.mono (fun u hu=>T.right_inv hu)
  have a':T.symm∘T=ᶠ[𝓝 y] id:=aT.mono (fun u hu=>T.left_inv hu)
  have ft:ContDiffAt ℝ ∞ T y:=
    an_existing_differentiable_inverse_of_a_genuine_smooth_coordinate_map_is_itself_smooth_at_the_same_actual_point_by_uniqueness_of_the_local_inverse
      T.symm T y ss db b a'
  have g:q∘c.symm=ᶠ[𝓝 y] (q∘d.symm)∘T:=by
    filter_upwards [aT] with u hu
    change q (c.symm u)=q (d.symm (d (c.symm u)))
    exact congrArg q (d.left_inv hu.2).symm
  exact (s0.comp y (contMDiffAt_iff_contDiffAt.mpr ft)).congr_of_eventuallyEq g

theorem ClassificationInput.the_actual_ordinary_generators_and_centered_physical_writers_on_a_component_give_both_the_whole_smooth_angular_manifold_and_its_actual_smooth_map_into_spacetime_without_a_uniform_infinite_order_IFT_room
    (H:ClassificationInput (M:=M) (S:=S)) {X:Type*}[TopologicalSpace X](q:X→M)
    (A:(i:X)→OriginalNormalizedSmoothNullLeafRoom H (q i))(e:X→OpenPartialHomeomorph X (ℝ×ℝ))
    (cent:∀x,x∈(e x).source)
    (src:∀i x,x∈(e i).source→((A i).read (q x)).2.1=e i x ∧ ContMDiffAt STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) ∞ (A i).read (q x))
    (base:∀x,ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel ∞ (q∘(e x).symm) (e x x))
    (once:∀i y,y∈(e i).target→ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel 1 (q∘(e i).symm) y):
    ∃B:ChartedSpace (ℝ×ℝ) X,let _ :ChartedSpace (ℝ×ℝ) X:=B
      IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ X ∧ ContMDiff 𝓘(ℝ,ℝ×ℝ) STModel ∞ q ∧
        atlas (ℝ×ℝ) X=range e:=by
  let r:=fun i:X=>fun p:M=>((A i).read p).2.1
  have sm:=the_native_writers_of_one_physical_label_surface_are_smooth_throughout_every_centered_screen_when_the_true_writers_are_smooth_at_their_own_centres_and_once_differentiable_on_their_own_full_targets
    q e r cent (fun i x h=>⟨(src i x h).1.symm,
      (show ContMDiffAt 𝓘(ℝ,OriginalGeneratorTubeParameters) 𝓘(ℝ,ℝ×ℝ) ∞
        (fun z:OriginalGeneratorTubeParameters=>z.2.1) ((A i).read (q x)) from
        contMDiffAt_iff_contDiffAt.mpr ((contDiff_fst.comp contDiff_snd).contDiffAt)).comp _ (src i x h).2⟩) base once
  obtain ⟨B,man,atls,_⟩:=
    H.every_true_ordinary_chart_overlap_of_the_same_actual_edge_is_smooth_through_its_own_native_spacetime_inverse_and_receiving_readout_so_the_component_owns_its_real_manifold_structure q A e cent src sm
  let _ :ChartedSpace (ℝ×ℝ) X:=B
  let _ :IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ X:=man
  have phys:ContMDiff 𝓘(ℝ,ℝ×ℝ) STModel ∞ q:=by
    intro x
    let c:=chartAt (ℝ×ℝ) x
    obtain ⟨i,eq⟩:c∈range e:=by rw [←atls];exact chart_mem_atlas _ _
    have cx:x∈(e i).source:=eq ▸ mem_chart_source (ℝ×ℝ) x
    have cr:ContMDiffAt 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,ℝ×ℝ) ∞ (e i) x:=by
      rw [eq]
      exact (contMDiffOn_chart (I:=𝓘(ℝ,ℝ×ℝ)) (x:=x)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source _ x))
    have g:q=ᶠ[𝓝 x] (q∘(e i).symm)∘(e i):=
      ((e i).open_source.eventually_mem cx).mono (fun u hu=>congrArg q ((e i).left_inv hu).symm)
    exact ((sm i _ ((e i).map_source cx)).comp x cr).congr_of_eventuallyEq g
  exact ⟨B,man,phys,atls⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_actual_ordinary_generators_and_centered_physical_writers_on_a_component_give_both_the_whole_smooth_angular_manifold_and_its_actual_smooth_map_into_spacetime_without_a_uniform_infinite_order_IFT_room
