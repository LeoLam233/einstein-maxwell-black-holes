import C30RSeatEndsReferenceAnnuli
open Set Filter Function Topology
open scoped Topology
namespace EMClassification.C30RSeatEnds
noncomputable section

/-- Rolling up all genuine local positive source rooms along a compact
edge gives a single injective *source* collar into the separated
completion of S₁. The radius space may itself be one-sided. This does
not assert injectivity on the orbit quotient; that is a degree count. -/
theorem compact_injectively_marked_separated_source_and_the_true_locally_embedded_original_rooms_make_the_entire_positive_time_graph_one_jointly_injective_source_collar
    {A C X:Type*}[TopologicalSpace A][TopologicalSpace C][CompactSpace C]
    [TopologicalSpace X][T2Space X](r:A)(J:A×C→X)
    (marks:Injective (fun y:C=>J (r,y)))
    (near:∀y:C,ContinuousAt J (r,y))
    (localInv:∀y:C,∃U:Set (A×C),U∈𝓝 (r,y) ∧ U.InjOn J):
    ∃O:Set A,IsOpen O ∧ r∈O ∧ (O×ˢ (univ:Set C)).InjOn J:=by
  let good:Set ((A×A)×(C×C)):= {z|J (z.1.1,z.2.1)=J (z.1.2,z.2.2)→(z.1.1,z.2.1)=(z.1.2,z.2.2)}
  let a:=fun z:(A×A)×(C×C)=>(z.1.1,z.2.1)
  let b:=fun z:(A×A)×(C×C)=>(z.1.2,z.2.2)
  have ac:Continuous a:=by dsimp only [a];fun_prop
  have bc:Continuous b:=by dsimp only [b];fun_prop
  have corner(y:C×C):good∈𝓝 ((r,r),y):=by
    have atA:Tendsto a (𝓝 ((r,r),y)) (𝓝 (r,y.1)):=ac.continuousAt
    have atB:Tendsto b (𝓝 ((r,r),y)) (𝓝 (r,y.2)):=bc.continuousAt
    by_cases e:y.1=y.2
    · obtain ⟨U,uh,one⟩:=localInv y.1
      have sh:U∈𝓝 (r,y.2):=e ▸ uh
      filter_upwards [atA uh,atB sh] with z ha hb
      exact fun eq=>one ha hb eq
    · obtain ⟨U,V,uo,vo,ju,jv,dis⟩:=t2_separation (fun h : J (r,y.1)=J (r,y.2)=>e (marks h))
      have fu:Tendsto (J∘a) (𝓝 ((r,r),y)) (𝓝 (J (r,y.1))):=(near y.1).tendsto.comp atA
      have fv:Tendsto (J∘b) (𝓝 ((r,r),y)) (𝓝 (J (r,y.2))):=(near y.2).tendsto.comp atB
      filter_upwards [fu (uo.mem_nhds ju),fv (vo.mem_nhds jv)] with z hu hv
      intro eq
      have equal:(J∘a) z=(J∘b) z:=eq
      exact False.elim (Set.disjoint_left.mp dis hu (equal.symm ▸ hv))
  have all:({(r,r)}:Set (A×A))×ˢ (univ:Set (C×C))⊆interior good:=by
    rintro ⟨v,y⟩ ⟨h,_⟩;obtain rfl:v=(r,r):=h;exact mem_interior_iff_mem_nhds.mpr (corner y)
  obtain ⟨T,V,op,_,rt,cover,inc⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior all
  obtain ⟨U,um,W,wm,uw⟩:=mem_nhds_prod_iff.mp (op.mem_nhds (rt (mem_singleton (r,r))))
  let O:=interior U∩interior W
  have rO:r∈O:=⟨mem_interior_iff_mem_nhds.mpr um,mem_interior_iff_mem_nhds.mpr wm⟩
  refine ⟨O,isOpen_interior.inter isOpen_interior,rO,?_⟩
  intro x hx y hy eq
  have test:((x.1,y.1),(x.2,y.2))∈good:=
    interior_subset (inc ⟨uw ⟨interior_subset hx.1.1,interior_subset hy.1.2⟩,cover (mem_univ _)⟩)
  exact test eq

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.compact_injectively_marked_separated_source_and_the_true_locally_embedded_original_rooms_make_the_entire_positive_time_graph_one_jointly_injective_source_collar
