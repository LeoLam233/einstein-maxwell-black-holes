import C30RSeatEndsExactAngularTransport
open Set Function Topology Filter
namespace EMClassification.C30RSeatEnds
noncomputable section
variable {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]

/-- The open part of a physical incidence relation, witnessed by actual
two-sided open coordinate charts. The intermediate chart parameter is allowed
to be an open subpatch of a chart or its translated parametrization. -/
def openIncidenceRegion (r:X→Y→Prop):Set X:=
  {x|∃(O:Set X)(T:Set O)(a:T→X)(b:T→Y),IsOpenEmbedding a ∧ IsOpenEmbedding b ∧
    x∈range a ∧ ∀t,r (a t) (b t)}

theorem open_incidence_region_is_open (r:X→Y→Prop):IsOpen (openIncidenceRegion r):=by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨O,T,a,b,oa,ob,start,hit⟩
  exact mem_of_superset (oa.isOpen_range.mem_nhds start) (fun z hz=>⟨O,T,a,b,oa,ob,hz,hit⟩)

theorem the_real_open_part_of_a_partial_one_to_one_incidence_is_an_open_embedding
    (r:X→Y→Prop)(funY:∀{x u v},r x u→ r x v→u=v)(funX:∀{x z y},r x y→ r z y→x=z):
    let U:=openIncidenceRegion r
    ∃f:U→Y,Continuous f ∧ Injective f ∧ IsOpenMap f ∧ (∀x,r x.val (f x)) ∧
      ∀x:U,∀y,r x.val y↔y=f x:=by
  classical
  intro U
  have uO:IsOpen U:=open_incidence_region_is_open r
  have existence(x:U):∃y,r x.val y:=by
    obtain ⟨O,T,a,b,oa,ob,⟨t,v⟩,h⟩:=x.property
    exact ⟨b t,v ▸ h t⟩
  let f:=fun x:U=>(existence x).choose
  have paid(x:U):r x.val (f x):=(existence x).choose_spec
  refine ⟨f,?_,fun _ _ h=>Subtype.ext (funX (paid _) (h.symm ▸ paid _)),?_,paid,fun x y=>⟨fun h=>funY h (paid x),fun h=>h.symm ▸ paid x⟩⟩
  · apply continuous_def.mpr
    intro V vo
    apply isOpen_iff_mem_nhds.mpr
    rintro x xv
    obtain ⟨O,T,a,b,oa,ob,⟨t,atx⟩,h⟩:=x.property
    have st:b t=f x:=funY (atx ▸ h t) (paid x)
    let W:=a '' (b ⁻¹' V)
    have op:IsOpen W:=oa.isOpenMap _ (vo.preimage ob.continuous)
    have here:x.val∈W:=⟨t,(show b t∈V by rw [st];exact xv),atx⟩
    apply mem_of_superset ((op.preimage (show Continuous (Subtype.val:U→X) from continuous_subtype_val)).mem_nhds here)
    rintro q ⟨i,iv,iq⟩
    have e:b i=f q:=funY (iq ▸ h i) (paid q)
    change f q∈V
    rw [←e];exact iv
  · intro A ao
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨x,xa,rfl⟩
    obtain ⟨O,T,a,b,oa,ob,⟨t,atx⟩,h⟩:=x.property
    let V: Set X:=Subtype.val '' A
    have vo:IsOpen V:=uO.isOpenEmbedding_subtypeVal.isOpenMap _ ao
    let W:=b '' (a ⁻¹' V)
    have wo:IsOpen W:=ob.isOpenMap _ (vo.preimage oa.continuous)
    have e:b t=f x:=funY (atx ▸ h t) (paid x)
    have here:f x∈W:=⟨t,⟨x,xa,atx.symm⟩,e⟩
    apply mem_of_superset (wo.mem_nhds here)
    rintro z ⟨i,⟨j,ja,point⟩,iz⟩
    exact ⟨j,ja,(funY (paid j) (point.symm ▸ h i)).trans iz⟩

theorem actual_homeomorphisms_carry_a_native_open_incidence_room_to_a_native_open_incidence_room
    (r:X→Y→Prop)(p:X≃ₜX)(d:Y≃ₜY)(push:∀x y,r x y→ r (p x) (d y)):
    ∀x∈openIncidenceRegion r,p x∈openIncidenceRegion r:=by
  rintro x ⟨O,T,a,b,oa,ob,⟨i,ix⟩,hit⟩
  exact ⟨O,T,p∘a,d∘b,p.isOpenEmbedding.comp oa,d.isOpenEmbedding.comp ob,⟨i,congrArg p ix⟩,fun t=>push _ _ (hit t)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_real_open_part_of_a_partial_one_to_one_incidence_is_an_open_embedding
