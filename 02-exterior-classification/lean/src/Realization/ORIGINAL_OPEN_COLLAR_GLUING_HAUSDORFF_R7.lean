import TOD2_REALIZATION_ORIGINAL_OPEN_COLLAR_GLUING_TOPOLOGY_R6

namespace EMClassification.ConverseGlue
open Set Function
noncomputable section
set_option autoImplicit false
variable {X I : Type*} {C:I→Type*} [TopologicalSpace X]
variable [∀i,TopologicalSpace (C i)]

private theorem separation_from_open_injection {Y W:Type*}
    [TopologicalSpace Y] [TopologicalSpace W] [T2Space Y]
    (f:Y→W) (inj:Injective f) (op:IsOpenMap f) (a b:Y) (ne:a≠b) :
    ∃(U V:Set W),IsOpen U∧IsOpen V∧f a∈U∧f b∈V∧Disjoint U V := by
  obtain ⟨U,V,Uo,Vo,aU,bV,D⟩ := t2_separation ne
  exact ⟨f '' U,f '' V,op _ Uo,op _ Vo,mem_image_of_mem _ aU,mem_image_of_mem _ bV,by
    rw [Set.disjoint_left] at D ⊢
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact D hx ((inj eq) ▸ hy)⟩

/-- Only separation on the true exterior overlap is needed. Distinct
points within any one actual chart already have disjoint neighborhoods. -/
theorem original_collar_gluing_isHausdorff
    (e : ∀i,OpenPartialHomeomorph (C i) X) [T2Space X] [∀i,T2Space (C i)]
    (sepExterior:∀(i:I) (c:C i),c∉(e i).source→∀x:X,
      ∃(V:Set X) (W:Set (C i)),IsOpen V∧IsOpen W∧x∈V∧c∈W∧
        Disjoint V (e i '' ((e i).source∩W)))
    (sepCollars:∀(i j:I),i≠j→∀(c:C i) (d:C j),
      c∉(e i).source→d∉(e j).source→
      ∃(V:Set (C i)) (W:Set (C j)),IsOpen V∧IsOpen W∧c∈V∧d∈W∧
        Disjoint (e i '' ((e i).source∩V)) (e j '' ((e j).source∩W))) :
    T2Space (Space e) := by
  have mixed (i:I) (c:C i) (hc:c∉(e i).source) (x:X) :
      ∃(U V:Set (Space e)),IsOpen U∧IsOpen V∧exteriorIncl e x∈U∧collarIncl e i c∈V∧Disjoint U V := by
    obtain ⟨U,V,Uo,Vo,xU,cV,H⟩ := sepExterior i c hc x
    refine ⟨exteriorIncl e '' U,collarIncl e i '' V,
      exteriorIncl_isOpen e _ Uo,collarIncl_isOpen e i _ Vo,
      mem_image_of_mem _ xU,mem_image_of_mem _ cV,?_⟩
    rw [Set.disjoint_left] at H ⊢
    rintro _ ⟨y,hy,rfl⟩ ey
    have N : y∈exteriorIncl e ⁻¹' (collarIncl e i '' V) := ey
    rw [exterior_preimage_collar] at N
    exact H hy N
  constructor
  rintro (x|⟨i,⟨a,ha⟩⟩) (y|⟨j,⟨b,hb⟩⟩) ne
  · exact separation_from_open_injection (exteriorIncl e) (exteriorIncl_injective e) (exteriorIncl_isOpen e) x y
      (fun h=>ne (congrArg (exteriorIncl e) h))
  · rw [←collarIncl_beyond e j b hb]
    exact mixed j b hb x
  · rw [←collarIncl_beyond e i a ha]
    obtain ⟨U,V,aU,bV,haV,hbU,D⟩ := mixed i a ha y
    exact ⟨V,U,bV,aU,hbU,haV,D.symm⟩
  · by_cases h:i=j
    · subst j
      rw [←collarIncl_beyond e i a ha,←collarIncl_beyond e i b hb] at ne ⊢
      exact separation_from_open_injection (collarIncl e i) (collarIncl_injective e i) (collarIncl_isOpen e i) a b
        (fun q=>ne (congrArg (collarIncl e i) q))
    · obtain ⟨U,V,Uo,Vo,aU,bV,D⟩ := sepCollars i j h a b ha hb
      rw [←collarIncl_beyond e i a ha,←collarIncl_beyond e j b hb]
      refine ⟨collarIncl e i '' U,collarIncl e j '' V,
        collarIncl_isOpen e i _ Uo,collarIncl_isOpen e j _ Vo,
        mem_image_of_mem _ aU,mem_image_of_mem _ bV,?_⟩
      rw [Set.disjoint_left] at D ⊢
      rintro _ ⟨c,hc,rfl⟩ eq
      have N : c∈collarIncl e i ⁻¹' (collarIncl e j '' V) := eq
      rw [collar_preimage_other_collar e i j h] at N
      exact D (mem_image_of_mem _ ⟨N.1,hc⟩) N.2

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_collar_gluing_isHausdorff
