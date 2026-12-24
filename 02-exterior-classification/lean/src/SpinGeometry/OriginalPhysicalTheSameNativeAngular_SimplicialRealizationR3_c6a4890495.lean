import C30RSeatSpin.OriginalPhysicalTheSameFanMapReadsExactlyBothSegmentsOfEveryPhysicalEdgeAndTheConvexConeOfEachOwnDiskR2
import C30RSeatSpin.OriginalPhysicalTheFiniteAngularCoordinateSimplicesMeetExactlyInTheirCommonOriginalLabelFaces

/-! The original compact angular surface realises the finite fan complex
on its own physical vertex, edge-midpoint, and face-centre labels.
All supports have at most three labels; closing under subsets gives
the actual face-to-face geometric simplicial complex. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "Rim" => sphere (0:ℂ) 1
local notation "Disk" => closedBall (0:ℂ) 1

variable {X : Type*} [TopologicalSpace X] [T2Space X]
variable {S : Set X} (F : ActualNativeAngularRoundDiskCensus S) (G : ActualNativePhysicalAngularSkeletonGraph S)

abbrev OriginalPhysicalFanRimVertex :=
  {p : ↥F.faces × ↥G.vertex // p.2.val∈frontier p.1.val}
abbrev OriginalPhysicalFanRimEdge :=
  {p : ↥F.faces × ↥G.edge // p.2.val⊆frontier p.1.val}

abbrev OriginalPhysicalFanStencil :=
  ↥G.vertex ⊕ ((↥G.edge × Bool) ⊕ (↥F.faces ⊕
    (OriginalPhysicalFanRimVertex F G ⊕ (OriginalPhysicalFanRimEdge F G × Bool))))

variable {F G}

private def wireHalf (W : ActualNativeAngularWireCatalogue G) (i : ↥G.edge) (right : Bool) :
    F.Label (G:=G) × F.Label (G:=G) :=
  if right then ⟨Sum.inl (W.midNode i),Sum.inl (W.rightNode i)⟩
  else ⟨Sum.inl (W.leftNode i),Sum.inl (W.midNode i)⟩

def originalPhysicalFanStencilLabels (W : ActualNativeAngularWireCatalogue G) :
    OriginalPhysicalFanStencil F G→Set (F.Label (G:=G))
  | .inl v=>{Sum.inl (Sum.inl v)}
  | .inr (.inl (i,r))=>{(wireHalf W i r).1,(wireHalf W i r).2}
  | .inr (.inr (.inl i))=>{Sum.inr i}
  | .inr (.inr (.inr (.inl e)))=>{Sum.inr e.val.1,Sum.inl (Sum.inl e.val.2)}
  | .inr (.inr (.inr (.inr (e,r))))=>{Sum.inr e.val.1,(wireHalf W e.val.2 r).1,(wireHalf W e.val.2 r).2}

def actualNativeAngularFanComplex (W : ActualNativeAngularWireCatalogue G) :
    Set (Set (F.Label (G:=G))) :=
  ⋃ k : OriginalPhysicalFanStencil F G, 𝒫 (originalPhysicalFanStencilLabels W k)

private theorem simplex_singleton {I : Type*} (i : I) :
    actualNativeAngularCoordinateSimplex ({i} : Set I)={actualNativeWireCoordinateUnit i} := by
  simp [actualNativeAngularCoordinateSimplex]

private theorem simplex_pair {I : Type*} (i j : I) :
    actualNativeAngularCoordinateSimplex ({i,j} : Set I)=
      segment ℝ (actualNativeWireCoordinateUnit i) (actualNativeWireCoordinateUnit j) := by
  simp [actualNativeAngularCoordinateSimplex,convexHull_pair]

private theorem simplex_triple {I : Type*} (i j k : I) :
    actualNativeAngularCoordinateSimplex ({i,j,k} : Set I)=
      convexJoin ℝ {actualNativeWireCoordinateUnit i}
        (segment ℝ (actualNativeWireCoordinateUnit j) (actualNativeWireCoordinateUnit k)) := by
  change convexHull ℝ (actualNativeWireCoordinateUnit '' ({i,j,k} : Set I))=_
  rw [image_insert_eq,image_insert_eq,image_singleton,convexHull_insert (insert_nonempty _ _),convexHull_pair]

namespace ActualNativeAngularGlobalFanMap

variable {W : ActualNativeAngularWireCatalogue G} {B : ActualNativeAngularSkeletonBarycentricMap W}
variable (A : ActualNativeAngularGlobalFanMap F B)

private theorem rim_reads_every_actual_physical_frontier_point (_A : ActualNativeAngularGlobalFanMap F B) (i : ↥F.faces) {x : X} (hx : x∈frontier i.val) :
    ∃ p : Rim,(F.boundaryPoint i p).val=x := by
  let q : closure i.val := ⟨x,hx.1⟩
  let z := (F.nativeDisk i).disk.symm q
  have eq : (F.nativeDisk i).disk z=q := (F.nativeDisk i).disk.apply_symm_apply q
  let p : Rim := ⟨z.val,((F.nativeDisk i).exactFrontier z).2 (eq.symm ▸ hx)⟩
  exact ⟨p,congrArg (fun s : closure i.val=>s.val) eq⟩

private theorem ray_segment_inside_image (i : ↥F.faces) (p : Rim) {x : F.Label (G:=G)→ℝ}
    (h : x∈segment ℝ (actualNativeWireCoordinateUnit (Sum.inr i))
      (A.coordinate (F.boundaryPoint i p).val)) : x∈range A.coordinate := by
  have cone : x∈convexJoin ℝ {actualNativeWireCoordinateUnit (Sum.inr i)}
      (range (fun q : Rim=>A.coordinate (F.boundaryPoint i q).val)) :=
    mem_convexJoin.mpr ⟨_,mem_singleton _,_,mem_range_self p,h⟩
  rw [←A.the_same_actual_disk_image_is_the_convex_join_of_its_real_labelled_centre_and_its_entire_physical_rim i] at cone
  obtain ⟨z,eq⟩ := cone
  exact ⟨((F.nativeDisk i).disk z).val,eq⟩

private theorem actual_range_of_an_original_edge_equals_the_simplices_of_its_two_native_half_stencils (i : ↥G.edge) :
    range (fun t : Icc (W.band i).left (W.band i).right=>A.coordinate (W.point i t).val) =
      actualNativeAngularCoordinateSimplex (originalPhysicalFanStencilLabels W (.inr (.inl (i,false)))) ∪
      actualNativeAngularCoordinateSimplex (originalPhysicalFanStencilLabels W (.inr (.inl (i,true)))) := by
  simpa only [originalPhysicalFanStencilLabels,wireHalf,Bool.false_eq_true,ite_false,ite_true,simplex_pair] using
    A.the_actual_closed_physical_wire_maps_onto_exactly_both_full_native_half_segments i

private theorem each_original_stencil_simplex_is_in_the_image_of_the_same_physical_fan
    (k : OriginalPhysicalFanStencil F G) :
    actualNativeAngularCoordinateSimplex (originalPhysicalFanStencilLabels W k)⊆range A.coordinate := by
  intro x h
  rcases k with v|rest
  · simp only [originalPhysicalFanStencilLabels,simplex_singleton,mem_singleton_iff] at h
    exact ⟨(W.vertexPoint v).val,(A.the_actual_angular_vertex_has_its_exact_label_coordinate v).trans h.symm⟩
  · rcases rest with ⟨i,r⟩|ks
    · have inWire := A.actual_range_of_an_original_edge_equals_the_simplices_of_its_two_native_half_stencils i
      have image : x∈range (fun t : Icc (W.band i).left (W.band i).right=>A.coordinate (W.point i t).val) := by
        rw [inWire]
        cases r
        · exact Or.inl h
        · exact Or.inr h
      obtain ⟨t,e⟩ := image
      exact ⟨(W.point i t).val,e⟩
    · rcases ks with i|ks
      · simp only [originalPhysicalFanStencilLabels,simplex_singleton,mem_singleton_iff] at h
        let p : Rim := ⟨1,by simp⟩
        let z := nativeRadialDiskPoint p 0 ⟨le_rfl,zero_le_one⟩
        have e := A.on_each_actual_ray_the_physical_coordinate_is_the_segment_from_its_own_centre_to_its_own_rim i p 0 ⟨le_rfl,zero_le_one⟩
        exact ⟨((F.nativeDisk i).disk z).val,(by simpa using e : A.coordinate ((F.nativeDisk i).disk z).val=
          actualNativeWireCoordinateUnit (Sum.inr i)).trans h.symm⟩
      · rcases ks with v|⟨e,r⟩
        · let i := v.val.1
          let a := v.val.2
          obtain ⟨p,pp⟩ := A.rim_reads_every_actual_physical_frontier_point i v.property
          have atRim : A.coordinate (F.boundaryPoint i p).val=actualNativeWireCoordinateUnit (Sum.inl (Sum.inl a)) :=
            (congrArg A.coordinate pp).trans (A.the_actual_angular_vertex_has_its_exact_label_coordinate a)
          apply A.ray_segment_inside_image i p
          rw [atRim]
          exact (Set.ext_iff.mp (simplex_pair _ _) x).1 h
        · let i := e.val.1
          let j := e.val.2
          let pair := wireHalf (F:=F) W j r
          have h1 : x∈convexJoin ℝ {actualNativeWireCoordinateUnit (Sum.inr i)}
              (segment ℝ (actualNativeWireCoordinateUnit pair.1) (actualNativeWireCoordinateUnit pair.2)) :=
            (Set.ext_iff.mp (simplex_triple _ _ _) x).1 h
          obtain ⟨c,hc,y,hy,seg⟩ := mem_convexJoin.mp h1
          obtain rfl : c=actualNativeWireCoordinateUnit (Sum.inr i) := mem_singleton_iff.mp hc
          have inWire := (Set.ext_iff.mp (simplex_pair pair.1 pair.2) y).2 hy
          have yr : y∈range (fun t : Icc (W.band j).left (W.band j).right=>A.coordinate (W.point j t).val) := by
            rw [A.actual_range_of_an_original_edge_equals_the_simplices_of_its_two_native_half_stencils]
            cases r
            · exact Or.inl inWire
            · exact Or.inr inWire
          obtain ⟨t,ht⟩ := yr
          change A.coordinate (W.point j t).val=y at ht
          have onRim : (W.point j t).val∈frontier i.val :=
            closure_minimal e.property isClosed_frontier ((W.band j).arc t).property
          obtain ⟨p,pp⟩ := A.rim_reads_every_actual_physical_frontier_point i onRim
          apply A.ray_segment_inside_image i p
          rwa [pp,ht]

private theorem every_original_angular_point_maps_into_one_of_its_own_finite_stencil_simplices
    (x : X) : ∃ k : OriginalPhysicalFanStencil F G,
      A.coordinate x∈actualNativeAngularCoordinateSimplex (originalPhysicalFanStencilLabels W k) := by
  by_cases onGraph : x∈S
  · let q : S := ⟨x,onGraph⟩
    rcases W.every_point_of_the_same_graph_is_its_native_vertex_or_its_own_open_edge_parameter q with
      ⟨v,eq⟩|⟨i,t,eq,_⟩
    · refine ⟨.inl v,?_⟩
      simp only [originalPhysicalFanStencilLabels,simplex_singleton,mem_singleton_iff]
      exact (congrArg (fun z : S=>A.coordinate z.val) eq.symm).trans (A.the_actual_angular_vertex_has_its_exact_label_coordinate v)
    · have member : A.coordinate x∈range (fun t : Icc (W.band i).left (W.band i).right=>A.coordinate (W.point i t).val) :=
        ⟨t,congrArg (fun z : S=>A.coordinate z.val) eq⟩
      rw [A.actual_range_of_an_original_edge_equals_the_simplices_of_its_two_native_half_stencils i] at member
      exact member.elim (fun h=>⟨.inr (.inl (i,false)),h⟩) (fun h=>⟨.inr (.inl (i,true)),h⟩)
  · obtain ⟨V,hV⟩ := mem_iUnion.mp ((Set.ext_iff.mp F.complement_exact x).1 (show x∈Sᶜ from onGraph))
    obtain ⟨v,xV⟩ := mem_iUnion.mp hV
    let i : ↥F.faces := ⟨V,v⟩
    let q : closure V := ⟨x,subset_closure xV⟩
    let z := (F.nativeDisk i).disk.symm q
    have orig : ((F.nativeDisk i).disk z).val=x :=
      congrArg (fun y : closure V=>y.val) ((F.nativeDisk i).disk.apply_symm_apply q)
    have inside : A.coordinate x∈range (fun t : Disk=>A.coordinate ((F.nativeDisk i).disk t).val) :=
      ⟨z,congrArg A.coordinate orig⟩
    rw [A.the_same_actual_disk_image_is_the_convex_join_of_its_real_labelled_centre_and_its_entire_physical_rim] at inside
    obtain ⟨c,hc,_,⟨p,rfl⟩,inSeg⟩ := mem_convexJoin.mp inside
    obtain rfl : c=actualNativeWireCoordinateUnit (Sum.inr i) := mem_singleton_iff.mp hc
    let b := F.boundaryPoint i p
    change A.coordinate x∈segment ℝ (actualNativeWireCoordinateUnit (Sum.inr i)) (A.coordinate b.val) at inSeg
    have bFront : b.val∈frontier V := (F.nativeDisk i).exactFrontier _ |>.1 p.property
    have all := (G.the_whole_actual_closed_face_boundary_is_its_finite_union_of_native_closed_edges_and_true_vertices
      (frontier V) isClosed_frontier (F.frontier_on_graph i)
      (fun _ x=> (F.nativeDisk i).each_true_boundary_point_of_that_same_angular_cell_has_its_own_injective_physical_boundary_arc x)).2
    have either := (Set.ext_iff.mp all b.val).1 bFront
    rcases either with named|edge
    · let j : ↥G.vertex := ⟨b.val,named.2⟩
      let k : OriginalPhysicalFanRimVertex F G := ⟨(i,j),named.1⟩
      have jj : A.coordinate b.val=actualNativeWireCoordinateUnit (Sum.inl (Sum.inl j)) :=
        A.the_actual_angular_vertex_has_its_exact_label_coordinate j
      rw [jj] at inSeg
      exact ⟨.inr (.inr (.inr (.inl k))), (Set.ext_iff.mp (simplex_pair _ _) _).2 inSeg⟩
    · obtain ⟨O,hO⟩ := mem_iUnion.mp edge
      obtain ⟨own,xO⟩ := mem_iUnion.mp hO
      let j : ↥G.edge := ⟨O,own.1⟩
      let k : OriginalPhysicalFanRimEdge F G := ⟨(i,j),own.2⟩
      let t := (W.band j).arc.symm ⟨b.val,xO⟩
      have jReads : (W.point j t).val=b.val :=
        congrArg (fun z : closure O=>z.val) ((W.band j).arc.apply_symm_apply ⟨b.val,xO⟩)
      have kIn : A.coordinate b.val∈range (fun t : Icc (W.band j).left (W.band j).right=>A.coordinate (W.point j t).val) :=
        ⟨t,congrArg A.coordinate jReads⟩
      rw [A.actual_range_of_an_original_edge_equals_the_simplices_of_its_two_native_half_stencils j] at kIn
      have assemble (r : Bool) (h : A.coordinate b.val∈actualNativeAngularCoordinateSimplex
          (originalPhysicalFanStencilLabels W (.inr (.inl (j,r))))) :
          ∃ k : OriginalPhysicalFanStencil F G,
            A.coordinate x∈actualNativeAngularCoordinateSimplex (originalPhysicalFanStencilLabels W k) := by
        let half := wireHalf (F:=F) W j r
        have hh := (Set.ext_iff.mp (simplex_pair half.1 half.2) _).1 h
        have joined : A.coordinate x∈convexJoin ℝ {actualNativeWireCoordinateUnit (Sum.inr i)}
            (segment ℝ (actualNativeWireCoordinateUnit half.1) (actualNativeWireCoordinateUnit half.2)) :=
          mem_convexJoin.mpr ⟨_,mem_singleton _,_,hh,inSeg⟩
        exact ⟨.inr (.inr (.inr (.inr (k,r)))),(Set.ext_iff.mp (simplex_triple _ _ _) _).2 joined⟩
      exact kIn.elim (assemble false) (assemble true)

theorem the_actual_angular_fan_image_is_exactly_the_realization_of_its_finite_physical_label_simplices :
    range A.coordinate=
      ⋃ σ∈actualNativeAngularFanComplex (F:=F) W,actualNativeAngularCoordinateSimplex σ := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨k,h⟩ := A.every_original_angular_point_maps_into_one_of_its_own_finite_stencil_simplices y
    exact mem_iUnion.mpr ⟨originalPhysicalFanStencilLabels W k,mem_iUnion.mpr
      ⟨mem_iUnion.mpr ⟨k,Subset.rfl⟩,h⟩⟩
  · intro h
    obtain ⟨σ,b⟩ := mem_iUnion.mp h
    obtain ⟨inside,point⟩ := mem_iUnion.mp b
    obtain ⟨k,sub⟩ := mem_iUnion.mp inside
    have mono : actualNativeAngularCoordinateSimplex σ⊆actualNativeAngularCoordinateSimplex (originalPhysicalFanStencilLabels W k) :=
      convexHull_mono (image_mono sub)
    exact A.each_original_stencil_simplex_is_in_the_image_of_the_same_physical_fan k (mono point)

end ActualNativeAngularGlobalFanMap

structure ActualOriginalAngularFiniteSimplicialRealization (I : Type*) (Y : Type*) [TopologicalSpace Y] where
  labelsFinite : Finite I
  complex : Set (Set I)
  finiteComplex : complex.Finite
  everyFacePresent : ∀ σ∈complex,∀ τ⊆σ,τ∈complex
  atMostTwoDimensional : ∀ σ∈complex,∃ a b c : I,σ⊆({a,b,c} : Set I)
  sameCarrier : Y ≃ₜ (⋃ σ∈complex,actualNativeAngularCoordinateSimplex σ)
  exactCommonFace : ∀ σ τ : Set I,actualNativeAngularCoordinateSimplex σ∩actualNativeAngularCoordinateSimplex τ=
    actualNativeAngularCoordinateSimplex (σ∩τ)

theorem actual_native_angular_fan_stencil_has_at_most_three_physical_labels
    (W : ActualNativeAngularWireCatalogue G) (k : OriginalPhysicalFanStencil F G) :
    ∃ a b c : F.Label (G:=G),originalPhysicalFanStencilLabels W k⊆({a,b,c} : Set (F.Label (G:=G))) := by
  rcases k with v|rest
  · let a : F.Label (G:=G) := Sum.inl (Sum.inl v)
    exact ⟨a,a,a,by simp [originalPhysicalFanStencilLabels,a]⟩
  · rcases rest with ⟨i,r⟩|ks
    · let a := (wireHalf (F:=F) W i r).1
      let b := (wireHalf (F:=F) W i r).2
      exact ⟨a,b,b,by simp [originalPhysicalFanStencilLabels,a,b]⟩
    · rcases ks with i|ks
      · let a : F.Label (G:=G) := Sum.inr i
        exact ⟨a,a,a,by simp [originalPhysicalFanStencilLabels,a]⟩
      · rcases ks with v|⟨e,r⟩
        · let a : F.Label (G:=G) := Sum.inr v.val.1
          let b : F.Label (G:=G) := Sum.inl (Sum.inl v.val.2)
          exact ⟨a,b,b,by simp [originalPhysicalFanStencilLabels,a,b]⟩
        · exact ⟨_,_,_,Subset.rfl⟩

theorem ActualNativeAngularGlobalFanMap.the_same_physical_fan_is_a_finite_geometric_two_dimensional_complex_with_every_original_face
    [CompactSpace X] {W : ActualNativeAngularWireCatalogue G} {B : ActualNativeAngularSkeletonBarycentricMap W}
    (A : ActualNativeAngularGlobalFanMap F B) :
    ∃ R : ActualOriginalAngularFiniteSimplicialRealization (F.Label (G:=G)) X,
      R.complex=actualNativeAngularFanComplex (F:=F) W ∧
        ∀ x,(R.sameCarrier x).val=A.coordinate x := by
  classical
  letI : Fintype ↥F.faces := F.finiteFaces.fintype
  letI : Fintype ↥G.vertex := G.finiteVertex.fintype
  letI : Fintype ↥G.edge := G.finiteEdge.fintype
  letI : Finite (OriginalPhysicalFanStencil F G) := inferInstance
  let Δ := actualNativeAngularFanComplex (F:=F) W
  have few (k : OriginalPhysicalFanStencil F G) : (originalPhysicalFanStencilLabels W k).Finite := by
    obtain ⟨a,b,c,h⟩ := actual_native_angular_fan_stencil_has_at_most_three_physical_labels W k
    exact (((Set.finite_singleton c).insert b).insert a).subset h
  have little : Δ.Finite := Set.finite_iUnion (fun k=>(few k).powerset)
  have sub (s : Set (F.Label (G:=G))) (hs : s∈Δ) (t : Set (F.Label (G:=G))) (st : t⊆s) :
      t∈Δ := by
    obtain ⟨k,ks⟩ := mem_iUnion.mp hs
    exact mem_iUnion.mpr ⟨k,st.trans ks⟩
  have dim (s : Set (F.Label (G:=G))) (hs : s∈Δ) :
      ∃ a b c : F.Label (G:=G),s⊆({a,b,c} : Set (F.Label (G:=G))) := by
    obtain ⟨k,ks⟩ := mem_iUnion.mp hs
    obtain ⟨a,b,c,d⟩ := actual_native_angular_fan_stencil_has_at_most_three_physical_labels W k
    exact ⟨a,b,c,ks.trans d⟩
  let eq := Equiv.ofInjective A.coordinate A.coordinate_injective
  have cont : Continuous eq := A.coordinate_continuous.subtype_mk _
  let home := cont.homeoOfEquivCompactToT2.trans (Homeomorph.setCongr A.the_actual_angular_fan_image_is_exactly_the_realization_of_its_finite_physical_label_simplices)
  let R : ActualOriginalAngularFiniteSimplicialRealization (F.Label (G:=G)) X :=
    ⟨inferInstance,Δ,little,sub,dim,home,
      two_original_angular_simplices_intersect_exactly_on_the_simplex_of_their_shared_physical_labels⟩
  exact ⟨R,rfl,fun _=>rfl⟩

universe u

theorem the_actual_original_compact_smooth_angular_surface_has_a_finite_geometric_two_dimensional_simplicial_realization
    {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace OriginalNativeAnglePlane Y] [IsManifold 𝓘(ℝ,OriginalNativeAnglePlane) ∞ Y] :
    ∃ I : Type u,Nonempty (ActualOriginalAngularFiniteSimplicialRealization I Y) := by
  obtain ⟨_,_,_,_,Q,G,_⟩ :=
    the_same_actual_compact_angular_surface_is_cut_into_genuine_round_disks_whose_boundaries_attach_only_along_whole_edges (Y:=Y)
  let F := Q.actual_round_disk_census
  let W := G.actual_native_wire_catalogue
  obtain ⟨B⟩ := W.the_actual_graph_has_its_one_continuous_injective_barycentric_map_with_each_actual_midpoint_retained
  obtain ⟨A⟩ := F.the_actual_original_angular_carrier_has_its_one_continuous_injective_whole_fan_map B
  obtain ⟨R,_⟩ := A.the_same_physical_fan_is_a_finite_geometric_two_dimensional_complex_with_every_original_face
  exact ⟨F.Label (G:=G),⟨R⟩⟩

#print axioms ActualNativeAngularGlobalFanMap.the_actual_angular_fan_image_is_exactly_the_realization_of_its_finite_physical_label_simplices
#print axioms ActualNativeAngularGlobalFanMap.the_same_physical_fan_is_a_finite_geometric_two_dimensional_complex_with_every_original_face
#print axioms the_actual_original_compact_smooth_angular_surface_has_a_finite_geometric_two_dimensional_simplicial_realization
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
