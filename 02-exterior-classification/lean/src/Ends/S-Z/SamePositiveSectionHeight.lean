import C30RSeatEndsCommonPositiveHeight
import C30RSeatEndsLocalPhysicalCollarCut
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- In native angular charts the actual R20 physical defining functions
determine one global positive-radius height for that SAME section over the
whole marked component. It is the only crossing in one common clock strip;
its selected boundary value is the old material graph. This does not
assert that the angular recut or the orbit projection is an immersion. -/
theorem the_same_original_section_in_its_genuine_ordinary_clock_rooms_has_one_actual_positive_height_and_one_uniform_uniqueness_strip_over_the_whole_marked_native_component
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {C:Type*}[TopologicalSpace C][CompactSpace C][ChartedSpace (ℝ×ℝ) C]
    (label:C→edgeOf R.sectionSet)(J:ℝ→ℝ×C→M)(u:C→ℝ)(uc:Continuous u)
    (ordinary:∀y,let p:=(label y).val.point;(p∈H.HplusClosed ∧ p∉H.HminusClosed) ∨ (p∈H.HminusClosed ∧ p∉H.HplusClosed))
    (hit:∀y,J 0 (u y,y)=(label y).val.point)
    (side:∀y,∀ᶠ w:(ℝ×C)×ℝ in 𝓝 ((0,y),u y),0<w.1.1→J w.1.1 (w.2,w.1.2)∈H.outside)
    (rooms:∀y,let e:=chartAt (ℝ×ℝ) y
      let E:=ℝ×(ℝ×ℝ);let K:=fun w:E×ℝ=>J w.1.1 (w.2,e.symm w.1.2)
      let a:E×ℝ:=((0,e y),u y);let k:=mfderiv 𝓘(ℝ,E×ℝ) STModel K a ((0:E),1)
      ContMDiffAt 𝓘(ℝ,E×ℝ) STModel ∞ K a ∧ k≠0 ∧ H.g (K a) k k=0):
    let E:=ℝ×(ℝ×ℝ)
    let onS:=fun (z:ℝ×C)(t:ℝ)=>∃out:J z.1 (t,z.2)∈H.outside,(⟨J z.1 (t,z.2),out⟩:H.outside)∈R.sectionSet
    ∃δ>0,∃η>0,∃g:ℝ×C→ℝ,(∀y,g (0,y)=u y) ∧
     (∀z:ℝ×C,0<z.1→z.1<δ→|g z-u z.2|<η ∧ onS z (g z) ∧ ∀t,|t-u z.2|<η→(onS z t ↔ t=g z)) ∧
     ∀y:C,let e:=chartAt (ℝ×ℝ) y
      ∃b:E→ℝ,b (0,e y)=u y ∧ ContDiffAt ℝ ∞ b (0,e y) ∧
        ∀ᶠ w:ℝ×C in 𝓝 (0,y),0<w.1→g w=b (w.1,e w.2):=by
  classical
  intro E onS
  have native(y:C):
      let e:=chartAt (ℝ×ℝ) y;let K:=fun w:E×ℝ=>J w.1.1 (w.2,e.symm w.1.2)
      ∃b:E→ℝ,b (0,e y)=u y ∧ ContDiffAt ℝ ∞ b (0,e y) ∧
        ∀ᶠ w:E×ℝ in 𝓝 ((0,e y),u y),∀out:K w∈H.outside,(⟨K w,out⟩:H.outside)∈R.sectionSet ↔ w.2=b w.1:=by
    intro e K
    have ey:y∈e.source:=mem_chart_source _ _
    have same:K ((0,e y),u y)=(label y).val.point:=by change J 0 (u y,e.symm (e y))=_;rw [e.left_inv ey];exact hit y
    exact at_each_true_ordinary_finite_label_the_same_original_section_itself_has_its_actual_local_smooth_material_clock_height_over_radius_and_the_two_angle_coordinates R (label y) (ordinary y) K (0,e y) (u y) same (rooms y).1 (rooms y).2
  choose b b0 bs localGraph using native
  let h:=fun (y:C)(w:ℝ×C)=>b y (w.1,(chartAt (ℝ×ℝ) y) w.2)
  have h0:∀y,h y (0,y)=u y:=b0
  have hc(y:C):ContinuousAt (h y) ((0:ℝ),y):=by
    let e:=chartAt (ℝ×ℝ) y
    let co:=fun z:ℝ×C=>(z.1,e z.2)
    have sc:ContinuousAt co ((0:ℝ),y):=continuousAt_fst.prodMk ((e.continuousAt (mem_chart_source _ _)).comp continuousAt_snd)
    exact ContinuousAt.comp (g:=b y) (f:=co) (x:=((0:ℝ),y)) (bs y).continuousAt sc
  have gr(y:C):∀ᶠ w:(ℝ×C)×ℝ in 𝓝 ((0,y),u y),0<w.1.1→(onS w.1 w.2 ↔ w.2=h y w.1):=by
    let e:=chartAt (ℝ×ℝ) y
    let wri:=fun w:(ℝ×C)×ℝ=>((w.1.1,e w.1.2),w.2)
    have ey:y∈e.source:=mem_chart_source _ _
    have angle:ContinuousAt (fun w:(ℝ×C)×ℝ=>w.1.2) (((0:ℝ),y),u y):=continuousAt_snd.comp continuousAt_fst
    have wc:ContinuousAt wri (((0:ℝ),y),u y):=((continuousAt_fst.comp continuousAt_fst).prodMk ((e.continuousAt ey).comp angle)).prodMk continuousAt_snd
    filter_upwards [wc.tendsto.eventually (localGraph y),angle.preimage_mem_nhds (e.open_source.mem_nhds ey),side y] with w localEq ha enter
    intro hr
    have q:e.symm (e w.1.2)=w.1.2:=e.left_inv ha
    have eq:∀o:J w.1.1 (w.2,w.1.2)∈H.outside,(⟨J w.1.1 (w.2,w.1.2),o⟩:H.outside)∈R.sectionSet ↔ w.2=h y w.1:=by
      change (∀o:J w.1.1 (w.2,e.symm (e w.1.2))∈H.outside,(⟨J w.1.1 (w.2,e.symm (e w.1.2)),o⟩:H.outside)∈R.sectionSet ↔ w.2=h y w.1) at localEq
      rwa [q] at localEq
    exact ⟨fun ⟨o,a⟩=>(eq o).mp a,fun a=>⟨enter hr,(eq (enter hr)).mpr a⟩⟩
  obtain ⟨δ,dp,η,ep,g,g0,cross,loc⟩:=all_original_local_clock_crossings_on_the_selected_positive_side_of_a_compact_marked_level_glue_to_one_actual_height_on_a_uniform_collar u uc onS h h0 hc gr
  exact ⟨δ,dp,η,ep,g,g0,cross,fun y=>⟨b y,b0 y,bs y,loc y⟩⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_original_section_in_its_genuine_ordinary_clock_rooms_has_one_actual_positive_height_and_one_uniform_uniqueness_strip_over_the_whole_marked_native_component
