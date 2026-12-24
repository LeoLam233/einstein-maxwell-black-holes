import C30RSeatSpin.OriginalPhysicalTheActualAngularFanHasExactlyItsPhysicalHalfWireSpokesAndThreeLabelTrianglesR3
import C30RSeatSpin.OriginalPhysicalEveryActualVertexOfTheSameAngularDiskRimHasExactlyTwoDistinctPhysicalBoundaryEdgesR3
import C30RSeatSpin.OriginalPhysicalTheSameNativeEmbeddedAngularGraphHasItsActualAxisAndTwoWholeIncidentPolygonFacesOnEveryOpenEdgeR2

/-! The true fan is a closed surface complex: a half-wire has both
original disk neighbours; a midpoint spoke has both halves of its
original wire; a vertex spoke has the two true rims at that vertex. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
universe u

variable {X : Type*} [TopologicalSpace X] [T2Space X] {S : Set X}
variable {G : ActualNativePhysicalAngularSkeletonGraph S}
variable {F : ActualNativeAngularRoundDiskCensus S}
local notation "L" => F.Label (G:=G)

private theorem pair_checks_both {A : Type*} (a b : A) (T : Set A) :
    ({a,b}:Set A)⊆T↔a∈T∧b∈T :=
  ⟨fun h=>⟨h (Or.inl rfl),h (Or.inr (mem_singleton b))⟩,
    fun h _ z=>z.elim (fun e=>e.symm ▸ h.1) (fun e=>(mem_singleton_iff.mp e).symm ▸ h.2)⟩

@[simp] theorem native_vertex_reads_in_the_same_fan_triangle
    (W : ActualNativeAngularWireCatalogue G) (k : OriginalPhysicalFanRimEdge F G) (b : Bool) (v : ↥G.vertex) :
    nativeFanVertex (F:=F) v∈actualFanTriangleLabels W k b↔v=W.trueHalfEndpoint k.val.2 b := by
  simp [actualFanTriangleLabels,nativeFanVertex,nativeFanMidpoint,nativeFanCentre]

@[simp] theorem native_midpoint_reads_in_the_same_fan_triangle
    (W : ActualNativeAngularWireCatalogue G) (k : OriginalPhysicalFanRimEdge F G) (b : Bool) (i : ↥G.edge) :
    nativeFanMidpoint (F:=F) i∈actualFanTriangleLabels W k b↔i=k.val.2 := by
  simp [actualFanTriangleLabels,nativeFanVertex,nativeFanMidpoint,nativeFanCentre]

@[simp] theorem native_centre_reads_in_the_same_fan_triangle
    (W : ActualNativeAngularWireCatalogue G) (k : OriginalPhysicalFanRimEdge F G) (b : Bool) (f : ↥F.faces) :
    nativeFanCentre (G:=G) f∈actualFanTriangleLabels W k b↔f=k.val.1 := by
  simp [actualFanTriangleLabels,nativeFanVertex,nativeFanMidpoint,nativeFanCentre]

theorem actual_fan_triangle_labels_retain_its_true_face_wire_and_half
    (W : ActualNativeAngularWireCatalogue G) :
    Injective (fun q : OriginalPhysicalFanRimEdge F G×Bool=>actualFanTriangleLabels W q.1 q.2) := by
  rintro ⟨k,b⟩ ⟨j,c⟩ (eq : actualFanTriangleLabels W k b=actualFanTriangleLabels W j c)
  have f0 : nativeFanCentre (G:=G) k.val.1∈actualFanTriangleLabels W k b := by simp
  have e0 : nativeFanMidpoint (F:=F) k.val.2∈actualFanTriangleLabels W k b := by simp
  have v0 : nativeFanVertex (F:=F) (W.trueHalfEndpoint k.val.2 b)∈actualFanTriangleLabels W k b := by simp
  rw [eq] at f0 e0 v0
  have fj := (native_centre_reads_in_the_same_fan_triangle W j c _).1 f0
  have ej := (native_midpoint_reads_in_the_same_fan_triangle W j c _).1 e0
  have same : k=j := Subtype.ext (Prod.ext fj ej)
  subst j
  have bj := (native_vertex_reads_in_the_same_fan_triangle W k c _).1 v0
  exact Prod.ext rfl (W.trueHalfEndpoint_injective k.val.2 bj)

def ActualClosedPhysicalFanTriangle (W : ActualNativeAngularWireCatalogue G) (T : Set L) : Prop :=
  T∈actualNativeAngularFanComplex (F:=F) W ∧
    ∃ a b c : L,a≠b ∧ a≠c ∧ b≠c ∧ T={a,b,c}

theorem each_same_physical_fan_edge_is_in_exactly_two_distinct_actual_recorded_triangles
    (W : ActualNativeAngularWireCatalogue G)
    (twoOriginalFaces : ∀ i : ↥G.edge,∃ f g : ↥F.faces,f≠g ∧
      ∀ j : ↥F.faces,i.val⊆frontier j.val↔j=f∨j=g)
    {a d : L} (ne : a≠d) (record : ({a,d}:Set L)∈actualNativeAngularFanComplex (F:=F) W) :
    ∃ A B : Set L,A≠B ∧ ActualClosedPhysicalFanTriangle W A ∧ ActualClosedPhysicalFanTriangle W B ∧
      ∀ T : Set L,ActualClosedPhysicalFanTriangle W T→(({a,d}:Set L)⊆T↔T=A∨T=B) := by
  let J := OriginalPhysicalFanRimEdge F G×Bool
  let tri (q : J) := actualFanTriangleLabels W q.1 q.2
  have pack (A B : J) (dif : A≠B)
      (complete : ∀ t : J,({a,d}:Set L)⊆tri t↔t=A∨t=B) :
      ∃ U V : Set L,U≠V ∧ ActualClosedPhysicalFanTriangle W U ∧ ActualClosedPhysicalFanTriangle W V ∧
        ∀ T : Set L,ActualClosedPhysicalFanTriangle W T→(({a,d}:Set L)⊆T↔T=U∨T=V) := by
    refine ⟨tri A,tri B,fun h=>dif (actual_fan_triangle_labels_retain_its_true_face_wire_and_half W h),
      actualFan_triangle_is_a_true_recorded_face_with_three_distinct_labels W A.1 A.2,
      actualFan_triangle_is_a_true_recorded_face_with_three_distinct_labels W B.1 B.2,?_⟩
    intro T ht
    obtain ⟨m,p,q,r,pq,pr,qr,rfl⟩ := ht
    obtain ⟨e,b,tag⟩ := each_actual_three_distinct_label_fan_simplex_is_one_true_physical_face_and_halfwire_triangle W pq pr qr m
    let t : J := (e,b)
    rw [show ({p,q,r}:Set L)=tri t from tag,complete]
    constructor
    · exact fun h=>h.elim (fun eq=>Or.inl (congrArg tri eq)) (fun eq=>Or.inr (congrArg tri eq))
    · exact fun h=>h.elim
        (fun eq=>Or.inl (actual_fan_triangle_labels_retain_its_true_face_wire_and_half W eq))
        (fun eq=>Or.inr (actual_fan_triangle_labels_retain_its_true_face_wire_and_half W eq))
  rcases each_actual_two_distinct_label_fan_simplex_is_a_physical_halfwire_or_one_of_its_true_radial_spokes
    W ne record with ⟨i,b,read⟩|⟨k,read⟩|⟨k,read⟩
  · obtain ⟨f,g,diff,faces⟩ := twoOriginalFaces i
    let kf : OriginalPhysicalFanRimEdge F G := ⟨(f,i),(faces f).2 (Or.inl rfl)⟩
    let kg : OriginalPhysicalFanRimEdge F G := ⟨(g,i),(faces g).2 (Or.inr rfl)⟩
    let uf : J := (kf,b)
    let ug : J := (kg,b)
    refine pack uf ug (fun h=>diff (congrArg (fun t : J=>t.1.val.1) h)) ?_
    rintro ⟨j,c⟩
    rw [read]
    change ({nativeFanMidpoint (F:=F) i,nativeFanVertex (F:=F) (W.trueHalfEndpoint i b)}:Set L)⊆actualFanTriangleLabels W j c ↔ _
    rw [pair_checks_both,native_midpoint_reads_in_the_same_fan_triangle,native_vertex_reads_in_the_same_fan_triangle]
    constructor
    · rintro ⟨same,ends⟩
      have faceSide := (faces j.val.1).1 (same.symm ▸ j.property)
      have h : W.trueHalfEndpoint i b=W.trueHalfEndpoint i c := by rw [←same] at ends; exact ends
      have clock := W.trueHalfEndpoint_injective i h
      rcases faceSide with fside|gside
      · exact Or.inl (Prod.ext (Subtype.ext (Prod.ext fside same.symm)) clock.symm)
      · exact Or.inr (Prod.ext (Subtype.ext (Prod.ext gside same.symm)) clock.symm)
    · rintro (q|q)
      · have k1 : j=kf := congrArg Prod.fst q
        have c1 : c=b := congrArg Prod.snd q
        rw [k1,c1]
        exact ⟨rfl,rfl⟩
      · have k1 : j=kg := congrArg Prod.fst q
        have c1 : c=b := congrArg Prod.snd q
        rw [k1,c1]
        exact ⟨rfl,rfl⟩
  · let f : J := (k,false)
    let g : J := (k,true)
    refine pack f g (fun h=>Bool.false_ne_true (congrArg Prod.snd h)) ?_
    rintro ⟨j,c⟩
    rw [read]
    change ({nativeFanCentre (G:=G) k.val.1,nativeFanMidpoint (F:=F) k.val.2}:Set L)⊆actualFanTriangleLabels W j c ↔ _
    rw [pair_checks_both,native_centre_reads_in_the_same_fan_triangle,native_midpoint_reads_in_the_same_fan_triangle]
    constructor
    · rintro ⟨same1,same2⟩
      have new : j=k := Subtype.ext (Prod.ext same1.symm same2.symm)
      subst j
      cases c <;> first | exact Or.inl rfl | exact Or.inr rfl
    · rintro (q|q)
      · have k1 : j=k := congrArg Prod.fst q
        rw [k1]
        exact ⟨rfl,rfl⟩
      · have k1 : j=k := congrArg Prod.fst q
        rw [k1]
        exact ⟨rfl,rfl⟩
  · let f := k.val.1
    let v := k.val.2
    obtain ⟨P,Q,hP,hQ,nePQ,full⟩ :=
      G.every_vertex_on_the_same_actual_round_cell_frontier_has_exactly_two_distinct_incident_native_boundary_edges
        (F.nativeDisk f) (F.frontier_on_graph f) v.property k.property
    let i : ↥G.edge := ⟨P,hP⟩
    let j : ↥G.edge := ⟨Q,hQ⟩
    have tP := (full P hP).2 (Or.inl rfl)
    have tQ := (full Q hQ).2 (Or.inr rfl)
    let aP : OriginalPhysicalFanRimEdge F G := ⟨(f,i),subset_closure.trans tP.1⟩
    let aQ : OriginalPhysicalFanRimEdge F G := ⟨(f,j),subset_closure.trans tQ.1⟩
    obtain ⟨s,sv,suniq⟩ := (W.trueVertex_mem_closure_iff_it_is_its_own_unique_half_endpoint i v).1 tP.2
    obtain ⟨t,tv,tuniq⟩ := (W.trueVertex_mem_closure_iff_it_is_its_own_unique_half_endpoint j v).1 tQ.2
    let p0 : J := (aP,s)
    let q0 : J := (aQ,t)
    refine pack p0 q0 (fun h=>nePQ (congrArg (fun u : J=>u.1.val.2.val) h)) ?_
    rintro ⟨u,b⟩
    rw [read]
    change ({nativeFanCentre (G:=G) f,nativeFanVertex (F:=F) v}:Set L)⊆actualFanTriangleLabels W u b ↔ _
    rw [pair_checks_both,native_centre_reads_in_the_same_fan_triangle,native_vertex_reads_in_the_same_fan_triangle]
    constructor
    · rintro ⟨uf,uv⟩
      have here : v.val∈closure u.val.2.val := by
        rw [uv]
        exact W.trueHalfEndpoint_mem_closure u.val.2 b
      have bound : closure u.val.2.val⊆frontier f.val := uf.symm ▸ closure_minimal u.property isClosed_frontier
      rcases (full _ u.val.2.property).1 ⟨bound,here⟩ with left|right
      · have eq : u.val.2=i := Subtype.ext left
        have time : W.trueHalfEndpoint i b=v := by rw [←eq]; exact uv.symm
        exact Or.inl (Prod.ext (Subtype.ext (Prod.ext uf.symm eq)) (suniq b time))
      · have eq : u.val.2=j := Subtype.ext right
        have time : W.trueHalfEndpoint j b=v := by rw [←eq]; exact uv.symm
        exact Or.inr (Prod.ext (Subtype.ext (Prod.ext uf.symm eq)) (tuniq b time))
    · rintro (sameP|sameQ)
      · have k1 : u=aP := congrArg Prod.fst sameP
        have c1 : b=s := congrArg Prod.snd sameP
        rw [k1,c1]
        exact ⟨rfl,sv.symm⟩
      · have k1 : u=aQ := congrArg Prod.fst sameQ
        have c1 : b=t := congrArg Prod.snd sameQ
        rw [k1,c1]
        exact ⟨rfl,tv.symm⟩

def ActualOriginalAngularFiniteSimplicialRealization.actualNativeClosedTriangle {K : Type*}
    (R : ActualOriginalAngularFiniteSimplicialRealization K X) (T : Set K) : Prop :=
  T∈R.complex ∧ ∃ a b c : K,a≠b ∧ a≠c ∧ b≠c ∧ T={a,b,c}

theorem the_same_compact_original_angular_carrier_has_one_actual_finite_triangulation_with_two_distinct_triangles_at_every_edge
    {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace OriginalNativeAnglePlane Y]
    [IsManifold 𝓘(ℝ,OriginalNativeAnglePlane) ∞ Y] :
    ∃ (K : Type u) (R : ActualOriginalAngularFiniteSimplicialRealization K Y),
      ∀ a d : K,a≠d→({a,d}:Set K)∈R.complex→
        ∃ A B : Set K,A≠B ∧ R.actualNativeClosedTriangle A ∧ R.actualNativeClosedTriangle B ∧
          ∀ T,R.actualNativeClosedTriangle T→(({a,d}:Set K)⊆T↔T=A∨T=B) := by
  obtain ⟨_,_,_,_,B,G,_,two⟩ :=
    the_true_original_compact_angular_surface_owns_one_polygon_graph_with_actual_axes_and_exactly_two_whole_faces_per_edge (X:=Y)
  let F := B.original.actual_round_disk_census
  let W := G.actual_native_wire_catalogue
  obtain ⟨B0⟩ := W.the_actual_graph_has_its_one_continuous_injective_barycentric_map_with_each_actual_midpoint_retained
  obtain ⟨A⟩ := F.the_actual_original_angular_carrier_has_its_one_continuous_injective_whole_fan_map B0
  obtain ⟨R,rc,_⟩ := A.the_same_physical_fan_is_a_finite_geometric_two_dimensional_complex_with_every_original_face
  refine ⟨_,R,?_⟩
  intro a d ne ad
  unfold ActualOriginalAngularFiniteSimplicialRealization.actualNativeClosedTriangle
  rw [rc] at ad ⊢
  apply each_same_physical_fan_edge_is_in_exactly_two_distinct_actual_recorded_triangles W _ ne ad
  intro i
  obtain ⟨f,g,ff,gg,distinct,read⟩ := two i.val i.property
  refine ⟨⟨f,ff⟩,⟨g,gg⟩,fun q=>distinct (congrArg Subtype.val q),?_⟩
  intro j
  constructor
  · intro incident
    exact ((read j.val j.property).1 (closure_minimal incident isClosed_frontier)).elim
      (fun h=>Or.inl (Subtype.ext h)) (fun h=>Or.inr (Subtype.ext h))
  · rintro (rfl|rfl)
    · exact subset_closure.trans ((read f ff).2 (Or.inl rfl))
    · exact subset_closure.trans ((read g gg).2 (Or.inr rfl))

#print axioms each_same_physical_fan_edge_is_in_exactly_two_distinct_actual_recorded_triangles
#print axioms the_same_compact_original_angular_carrier_has_one_actual_finite_triangulation_with_two_distinct_triangles_at_every_edge
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
