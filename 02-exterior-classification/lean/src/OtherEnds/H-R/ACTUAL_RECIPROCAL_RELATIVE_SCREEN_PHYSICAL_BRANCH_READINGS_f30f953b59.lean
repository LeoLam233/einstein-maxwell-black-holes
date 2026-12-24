import TOD6_ACTUAL_HORIZON_BOTH_SMOOTH_PHYSICAL_RIGIDITY_FROM_ORIGINAL_INPUT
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

theorem reciprocal_screen_germs_with_relative_continuity_own_an_open_homeomorphism_whose_entire_source_also_retains_any_specified_original_label_property_valid_on_its_true_germ
    {E X:Type*} [TopologicalSpace E] [TopologicalSpace X]
    (S:Set X) (p:E) (i:E→X) (r:X→E) (sr:r (i p)=p) (mem:i p∈S) (good:E→Prop) (valid:∀ᶠ y in 𝓝 p,good y)
    (source:∀ᶠ b in 𝓝 p,ContinuousAt i b ∧ i b∈S ∧ r (i b)=b)
    (target:∀ᶠ x in 𝓝 (i p),∀hx:x∈S,ContinuousAt (fun w:S=>r w.val) (⟨x,hx⟩:S) ∧ i (r x)=x):
    ∃(U:Set E)(V:Set S),IsOpen U ∧ p∈U ∧ IsOpen V ∧ (⟨i p,mem⟩:S)∈V ∧
      (∀y∈U,good y) ∧ ∃e:U≃ₜV,(∀y:U,((e y).val:X)=i y.val) ∧ (∀x:V,(e.symm x).val=r x.val.val):=by
  obtain ⟨W,inW,wo,wp⟩:=_root_.mem_nhds_iff.mp target
  have enters:∀ᶠ b in 𝓝 p,i b∈W:=source.self_of_nhds.1.eventually (wo.mem_nhds wp)
  obtain ⟨U,inU,uo,up⟩:=_root_.mem_nhds_iff.mp ((source.and enters).and valid)
  have us(b:E)(hb:b∈U): (ContinuousAt i b ∧ i b∈S ∧ r (i b)=b) ∧ i b∈W:=(inU hb).1
  have ws(x:S)(hx:x.val∈W):ContinuousAt (fun v:S=>r v.val) x ∧ i (r x.val)=x.val:=inW hx x.property
  let V:Set S:={x|x.val∈W ∧ r x.val∈U}
  have vw:IsOpen V:=by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have fst:∀ᶠ z:S in 𝓝 x,z.val∈W:=continuous_subtype_val.continuousAt.eventually (wo.mem_nhds hx.1)
    have snd:∀ᶠ z:S in 𝓝 x,r z.val∈U:=(ws x hx.1).1.eventually (uo.mem_nhds hx.2)
    exact fst.and snd
  have vp:(⟨i p,mem⟩:S)∈V:=⟨wp,sr.symm ▸ up⟩
  let f:U→V:=fun y=>⟨⟨i y.val,(us y.val y.property).1.2.1⟩,(us y.val y.property).2,(us y.val y.property).1.2.2.symm ▸ y.property⟩
  let g:V→U:=fun x=>⟨r x.val.val,x.property.2⟩
  have fc:Continuous f:=by
    let rr:U→S:=fun y=>⟨i y.val,(us y.val y.property).1.2.1⟩
    have gi:Continuous (fun y:U=>i y.val):=continuous_iff_continuousAt.mpr (fun y=>(us y.val y.property).1.1.comp continuous_subtype_val.continuousAt)
    have ur:Continuous rr:=gi.subtype_mk _
    exact ur.subtype_mk _
  have gc:Continuous g:=by
    have val:Continuous (fun x:V=>x.val):=continuous_subtype_val
    have gr:Continuous (fun x:V=>r x.val.val):=by
      apply continuous_iff_continuousAt.mpr
      intro x
      have one:Tendsto (fun k:S=>r k.val) (𝓝 x.val) (𝓝 (r x.val.val)):=(ws x.val x.property.1).1.tendsto
      exact one.comp (val.tendsto x)
    exact gr.subtype_mk _
  let e:U≃ₜV:=
    { toFun:=f, invFun:=g,
      left_inv:=fun y=>Subtype.ext (us y.val y.property).1.2.2,
      right_inv:=fun x=>Subtype.ext (Subtype.ext (ws x.val x.property.1).2),
      continuous_toFun:=fc,continuous_invFun:=gc }
  exact ⟨U,V,uo,up,vw,vp,fun _ h=>(inU h).2,e,fun _=>rfl,fun _=>rfl⟩
end
end EMClassification
#print axioms EMClassification.reciprocal_screen_germs_with_relative_continuity_own_an_open_homeomorphism_whose_entire_source_also_retains_any_specified_original_label_property_valid_on_its_true_germ
