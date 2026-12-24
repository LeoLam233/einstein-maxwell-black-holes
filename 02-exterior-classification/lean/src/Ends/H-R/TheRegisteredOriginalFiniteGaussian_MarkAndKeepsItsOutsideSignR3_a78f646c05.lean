import C30RSeatEndsTheGenuineFullRankGaussianRoomAtEveryFiniteOrdinaryAxisMarkHasExactlyItsOwnPositiveOriginalExteriorHalfAsSoonAsItsMaterialRadialRayEntersR2
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
theorem the_genuine_original_finite_gaussian_inverse_at_this_mark_gives_a_two_sided_physical_event_reader_in_its_original_time_and_angle_and_detects_its_signed_radial_half
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
    (H:ClassificationInput (M:=M) (S:=S))(V:ℝ×C→M)(J:ℝ→ℝ×C→M)(κ t:ℝ)(y:C)
    (price:ActualRegularLogGaussianPrice H V J κ t y)(axis:∀w,J 0 w=V w)
    (signed:∀ᶠ w:ℝ×(ℝ×C) in 𝓝 ((0:ℝ),(t,y)),J w.1 w.2∈H.outside↔0<w.1):
    let u:=chartAt Ω y;let x:=(((0:ℝ),u y),t);let K:=fun w:(ℝ×Ω)×ℝ=>J w.1.1 (w.2,u.symm w.1.2)
    K x=V (t,y) ∧ ContinuousAt K x ∧
      (∀ᶠ w:(ℝ×Ω)×ℝ in 𝓝 x,K w∈H.outside↔0<w.1.1) ∧
      ∃L:M→(ℝ×Ω)×ℝ,Tendsto L (𝓝 (V (t,y))) (𝓝 x) ∧ (∀ᶠ m in 𝓝 (V (t,y)),K (L m)=m) ∧
        (∀ᶠ w in 𝓝 x,L (K w)=w):=by
  classical
  intro u x K
  let I:=ℝ×(ℝ×Ω);let x₀:I:=(0,(t,u y));let u₀:=fun w:I=>(w.2.1,u.symm w.2.2)
  let p:=V (u₀ x₀)
  let nat:=fun w:I=>J w.1 (u₀ w)
  let chart:=extChartAt STModel p
  let written:=fun w:I=>chart (nat w)
  have y0:y∈u.source:=mem_chart_source _ _
  have co:u.symm (u y)=y:=u.left_inv y0
  have py:p=V (t,y):=congrArg V (Prod.ext rfl co)
  have cx:nat x₀=p:=axis _
  obtain ⟨⟨A,O,oo,ox,oa,ag,price'⟩,_⟩:=price
  have physical:∀ᶠ w:I in 𝓝 x₀,nat w∈chart.source:=(show ∀ᶠ w:I in 𝓝 x₀,w∈O from oo.mem_nhds ox).mono (fun w h=>(price' w h).1)
  have localRoom:=the_genuine_written_inverse_at_each_ordinary_material_angle_is_a_true_local_open_inverse_on_the_whole_native_product_not_a_change_of_angular_label (fun w:ℝ×(ℝ×C)=>J w.1 w.2) t y p physical ⟨A,oa ox,(show ∀ᶠ w:I in 𝓝 x₀,w∈O from oo.mem_nhds ox).mono (fun w h=>(ag h).symm)⟩
  obtain ⟨L,inSrc,eq⟩:=localRoom
  let z₀:ℝ×(ℝ×C):=(0,(t,y))
  have ge:L z₀=V (t,y):=eq.self_of_nhds.symm.trans (axis _)
  have tz:V (t,y)∈L.target:=ge ▸ L.map_source inSrc
  have gz:L.symm (V (t,y))=z₀:=by rw [←ge,L.left_inv inSrc]
  let rd:=fun z:ℝ×(ℝ×C)=>((z.1,u z.2.2),z.2.1)
  let wr:=fun w:(ℝ×Ω)×ℝ=>(w.1.1,(w.2,u.symm w.1.2))
  have r0:rd z₀=x:=rfl
  have w0:wr x=z₀:=Prod.ext rfl (Prod.ext rfl co)
  have uc:ContinuousAt rd z₀:=by
    apply ContinuousAt.prodMk _ (continuousAt_fst.comp (f:=Prod.snd) continuousAt_snd)
    exact continuousAt_fst.prodMk ((u.continuousAt y0).comp (f:=fun z:ℝ×(ℝ×C)=>z.2.2) (continuousAt_snd.comp (f:=Prod.snd) continuousAt_snd))
  have wc:ContinuousAt wr x:=(continuousAt_fst.comp (f:=Prod.fst) continuousAt_fst).prodMk (continuousAt_snd.prodMk ((u.symm.continuousAt (u.map_source y0)).comp (f:=fun w:(ℝ×Ω)×ℝ=>w.1.2) (continuousAt_snd.comp (f:=Prod.fst) continuousAt_fst)))
  have tr:Tendsto wr (𝓝 x) (𝓝 z₀):=w0 ▸ wc.tendsto
  have iv:Tendsto L.symm (𝓝 (V (t,y))) (𝓝 z₀):=gz ▸ (L.symm.continuousAt tz).tendsto
  have ny:∀ᶠ z:ℝ×(ℝ×C) in 𝓝 z₀,z.2.2∈u.source:=(continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds (u.open_source.mem_nhds y0)
  have nu:∀ᶠ w:(ℝ×Ω)×ℝ in 𝓝 x,w.1.2∈u.target:=(continuous_snd.comp continuous_fst).continuousAt.preimage_mem_nhds (u.open_target.mem_nhds (u.map_source y0))
  have jac:ContinuousAt (fun v:ℝ×(ℝ×C)=>J v.1 v.2) z₀:= (L.continuousAt inSrc).congr_of_eventuallyEq eq
  refine ⟨?_,(show ContinuousAt (fun v:ℝ×(ℝ×C)=>J v.1 v.2) (wr x) from w0.symm ▸ jac).comp (f:=wr) wc,tr.eventually signed,rd ∘ L.symm,uc.tendsto.comp iv,?_,?_⟩
  · change J 0 (t,u.symm (u y))=V (t,y);rw [co,axis]
  · filter_upwards [iv.eventually ny,iv.eventually eq,L.open_target.mem_nhds tz] with m cy eq' cm
    change J (L.symm m).1 ((L.symm m).2.1,u.symm (u (L.symm m).2.2))=m
    rw [u.left_inv cy];exact eq'.trans (L.right_inv cm)
  · filter_upwards [nu,tr.eventually eq,tr.eventually (L.open_source.mem_nhds inSrc)] with w cy eq' cm
    change rd (L.symm (J (wr w).1 (wr w).2))=w
    rw [eq',L.left_inv cm]
    change ((w.1.1,u (u.symm w.1.2)),w.2)=w
    rw [u.right_inv cy]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_original_finite_gaussian_inverse_at_this_mark_gives_a_two_sided_physical_event_reader_in_its_original_time_and_angle_and_detects_its_signed_radial_half
