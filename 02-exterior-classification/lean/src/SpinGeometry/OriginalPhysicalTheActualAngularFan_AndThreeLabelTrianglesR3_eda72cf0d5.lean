import C30RSeatSpin.OriginalPhysicalTheSameNativeAngularFanIsExactlyAFiniteTwoDimensionalSimplicialRealizationR3

/-! All two- and three-node simplices use the exact physical stencil:
a half wire, a radial edge, or an incident face-edge half. No additional
formal edges or triangles arise from closure under taking faces. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X] [T2Space X] {S : Set X}
variable {G : ActualNativePhysicalAngularSkeletonGraph S}
variable {F : ActualNativeAngularRoundDiskCensus S}
local notation "L" => F.Label (G:=G)

def nativeFanVertex (v : ↥G.vertex) : L := Sum.inl (Sum.inl v)
def nativeFanMidpoint (i : ↥G.edge) : L := Sum.inl (Sum.inr i)
def nativeFanCentre (j : ↥F.faces) : L := Sum.inr j

def ActualNativeAngularWireCatalogue.trueHalfEndpoint (W : ActualNativeAngularWireCatalogue G)
    (i : ↥G.edge) (b : Bool) : ↥G.vertex :=
  if b then ⟨(W.band i).finish,W.right_mem i⟩ else ⟨(W.band i).start,W.left_mem i⟩

theorem ActualNativeAngularWireCatalogue.trueHalfEndpoint_injective (W : ActualNativeAngularWireCatalogue G)
    (i : ↥G.edge) : Function.Injective (W.trueHalfEndpoint i) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact (W.left_ne_right i (congrArg (fun v : ↥G.vertex=>(Sum.inl v : ActualNativeAngularWireNode G)) h)).elim
  · exact (W.left_ne_right i (congrArg (fun v : ↥G.vertex=>(Sum.inl v : ActualNativeAngularWireNode G)) h.symm)).elim
  · rfl

theorem ActualNativeAngularWireCatalogue.trueHalfEndpoint_mem_closure (W : ActualNativeAngularWireCatalogue G)
    (i : ↥G.edge) (b : Bool) : (W.trueHalfEndpoint i b).val∈closure i.val := by
  cases b
  · exact ((W.band i).arc (W.leftT i)).property
  · exact ((W.band i).arc (W.rightT i)).property

theorem ActualNativeAngularWireCatalogue.trueVertex_mem_closure_iff_it_is_its_own_unique_half_endpoint
    (W : ActualNativeAngularWireCatalogue G) (i : ↥G.edge) (v : ↥G.vertex) :
    v.val∈closure i.val ↔ ∃! b,W.trueHalfEndpoint i b=v := by
  constructor
  · intro since
    have off := fun h=>Set.disjoint_left.mp (G.verticesOffInteriors i.val i.property) h v.property
    have pair := ((W.band i).the_boundary_has_exactly_its_two_distinct_original_endpoints).1.le ⟨since,off⟩
    rcases pair with a|b
    · refine ⟨false,Subtype.ext a.symm,?_⟩
      intro j h
      exact W.trueHalfEndpoint_injective i (h.trans (Subtype.ext a.symm).symm)
    · refine ⟨true,Subtype.ext b.symm,?_⟩
      intro j h
      exact W.trueHalfEndpoint_injective i (h.trans (Subtype.ext b.symm).symm)
  · rintro ⟨b,h,_⟩
    exact h ▸ W.trueHalfEndpoint_mem_closure i b

def actualFanWirePair (W : ActualNativeAngularWireCatalogue G) (i : ↥G.edge) (b : Bool) : Set L :=
  {nativeFanMidpoint (F:=F) i,nativeFanVertex (F:=F) (W.trueHalfEndpoint i b)}

def actualFanRadialWirePair (k : OriginalPhysicalFanRimEdge F G) : Set L :=
  {nativeFanCentre (G:=G) k.val.1,nativeFanMidpoint (F:=F) k.val.2}

def actualFanRadialVertexPair (k : OriginalPhysicalFanRimVertex F G) : Set L :=
  {nativeFanCentre (G:=G) k.val.1,nativeFanVertex (F:=F) k.val.2}

def actualFanTriangleLabels (W : ActualNativeAngularWireCatalogue G)
    (k : OriginalPhysicalFanRimEdge F G) (b : Bool) : Set L :=
  {nativeFanCentre (G:=G) k.val.1,nativeFanMidpoint (F:=F) k.val.2,
    nativeFanVertex (F:=F) (W.trueHalfEndpoint k.val.2 b)}

def actualFanEndpointOnItsOwnRim (W : ActualNativeAngularWireCatalogue G)
    (k : OriginalPhysicalFanRimEdge F G) (b : Bool) : OriginalPhysicalFanRimVertex F G :=
  ⟨⟨k.val.1,W.trueHalfEndpoint k.val.2 b⟩,
    (closure_minimal k.property isClosed_frontier) (W.trueHalfEndpoint_mem_closure _ _)⟩

theorem actualFan_triangle_labels_read_exactly_the_original_physical_stencil
    (W : ActualNativeAngularWireCatalogue G) (k : OriginalPhysicalFanRimEdge F G) (b : Bool) :
    originalPhysicalFanStencilLabels W (.inr (.inr (.inr (.inr (k,b)))))=
      actualFanTriangleLabels W k b := by
  cases b
  · change ({nativeFanCentre (G:=G) k.val.1,nativeFanVertex (F:=F) (W.trueHalfEndpoint k.val.2 false),
      nativeFanMidpoint (F:=F) k.val.2}:Set L)=actualFanTriangleLabels W k false
    ext x
    simp only [actualFanTriangleLabels,mem_insert_iff,mem_singleton_iff]
    tauto
  · rfl

theorem actualFan_wire_pair_reads_its_exact_original_half_stencil
    (W : ActualNativeAngularWireCatalogue G) (i : ↥G.edge) (b : Bool) :
    originalPhysicalFanStencilLabels W (.inr (.inl (i,b)))=actualFanWirePair (F:=F) W i b := by
  cases b
  · change ({nativeFanVertex (F:=F) (W.trueHalfEndpoint i false),nativeFanMidpoint (F:=F) i}:Set L)=actualFanWirePair W i false
    ext x
    simp only [actualFanWirePair,mem_insert_iff,mem_singleton_iff]
    tauto
  · rfl

theorem actualFan_radial_vertex_pair_reads_its_exact_original_spoke_stencil
    (W : ActualNativeAngularWireCatalogue G) (k : OriginalPhysicalFanRimVertex F G) :
    originalPhysicalFanStencilLabels W (.inr (.inr (.inr (.inl k))))=actualFanRadialVertexPair k := rfl

theorem actualFan_triangle_is_a_true_recorded_face_with_three_distinct_labels
    (W : ActualNativeAngularWireCatalogue G) (k : OriginalPhysicalFanRimEdge F G) (b : Bool) :
    actualFanTriangleLabels W k b∈actualNativeAngularFanComplex (F:=F) W ∧
    ∃ a d e : L,a≠d ∧ a≠e ∧ d≠e ∧ actualFanTriangleLabels W k b={a,d,e} := by
  refine ⟨mem_iUnion.mpr ⟨.inr (.inr (.inr (.inr (k,b)))),?_⟩,
    nativeFanCentre k.val.1,nativeFanMidpoint k.val.2,nativeFanVertex (W.trueHalfEndpoint k.val.2 b),
    by simp [nativeFanCentre,nativeFanMidpoint],by simp [nativeFanCentre,nativeFanVertex],
    by simp [nativeFanMidpoint,nativeFanVertex],rfl⟩
  exact (actualFan_triangle_labels_read_exactly_the_original_physical_stencil W k b).symm ▸ Subset.rfl

private theorem same_pair_subset_pair_and_its_distinct_labels {A : Type*} {a b p q : A}
    (distinct : a≠b) (sub : ({a,b}:Set A)⊆{p,q}) : ({a,b}:Set A)={p,q} := by
  have h := sub (show a∈({a,b}:Set A) from Or.inl rfl)
  have k := sub (show b∈({a,b}:Set A) from Or.inr (mem_singleton b))
  ext t
  simp only [mem_insert_iff,mem_singleton_iff] at *
  grind

private theorem same_triple_subset_three_and_its_real_three_distinct_labels {A : Type*}
    {a b c p q r : A} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (sub : ({a,b,c}:Set A)⊆{p,q,r}) : ({a,b,c}:Set A)={p,q,r} := by
  have h := sub (show a∈({a,b,c}:Set A) from Or.inl rfl)
  have k := sub (show b∈({a,b,c}:Set A) from Or.inr (Or.inl rfl))
  have l := sub (show c∈({a,b,c}:Set A) from Or.inr (Or.inr (mem_singleton c)))
  ext t
  simp only [mem_insert_iff,mem_singleton_iff] at *
  grind

private theorem no_actual_three_distinct_points_fit_into_a_pair {A : Type*} {a b c p q : A}
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (sub : ({a,b,c}:Set A)⊆{p,q}) : False := by
  have h := sub (show a∈({a,b,c}:Set A) from Or.inl rfl)
  have k := sub (show b∈({a,b,c}:Set A) from Or.inr (Or.inl rfl))
  have l := sub (show c∈({a,b,c}:Set A) from Or.inr (Or.inr (mem_singleton c)))
  simp only [mem_insert_iff,mem_singleton_iff] at *
  grind

theorem each_actual_three_distinct_label_fan_simplex_is_one_true_physical_face_and_halfwire_triangle
    (W : ActualNativeAngularWireCatalogue G) {a d e : L} (ad : a≠d) (ae : a≠e) (de : d≠e)
    (actual : ({a,d,e}:Set L)∈actualNativeAngularFanComplex (F:=F) W) :
    ∃ (k : OriginalPhysicalFanRimEdge F G) (b : Bool),({a,d,e}:Set L)=actualFanTriangleLabels W k b := by
  obtain ⟨j,sub⟩ := mem_iUnion.mp actual
  change ({a,d,e}:Set L)⊆originalPhysicalFanStencilLabels W j at sub
  rcases j with v | (⟨i,b⟩ | (f | (k | ⟨k,b⟩)))
  · exact (no_actual_three_distinct_points_fit_into_a_pair ad ae de
      ((show ({a,d,e}:Set L)⊆{nativeFanVertex v} from sub).trans (singleton_subset_iff.mpr
        (show nativeFanVertex v∈({nativeFanVertex v,nativeFanVertex v}:Set L) from Or.inl rfl)))).elim
  · rw [actualFan_wire_pair_reads_its_exact_original_half_stencil] at sub
    exact (no_actual_three_distinct_points_fit_into_a_pair ad ae de sub).elim
  · exact (no_actual_three_distinct_points_fit_into_a_pair ad ae de
      ((show ({a,d,e}:Set L)⊆{nativeFanCentre f} from sub).trans (singleton_subset_iff.mpr
        (show nativeFanCentre f∈({nativeFanCentre f,nativeFanCentre f}:Set L) from Or.inl rfl)))).elim
  · rw [actualFan_radial_vertex_pair_reads_its_exact_original_spoke_stencil] at sub
    exact (no_actual_three_distinct_points_fit_into_a_pair ad ae de sub).elim
  · rw [actualFan_triangle_labels_read_exactly_the_original_physical_stencil] at sub
    exact ⟨k,b,same_triple_subset_three_and_its_real_three_distinct_labels ad ae de sub⟩

theorem each_actual_two_distinct_label_fan_simplex_is_a_physical_halfwire_or_one_of_its_true_radial_spokes
    (W : ActualNativeAngularWireCatalogue G) {a d : L} (ne : a≠d)
    (actual : ({a,d}:Set L)∈actualNativeAngularFanComplex (F:=F) W) :
    (∃ (i : ↥G.edge) (b : Bool),({a,d}:Set L)=actualFanWirePair (F:=F) W i b) ∨
    (∃ k : OriginalPhysicalFanRimEdge F G,({a,d}:Set L)=actualFanRadialWirePair k) ∨
    (∃ k : OriginalPhysicalFanRimVertex F G,({a,d}:Set L)=actualFanRadialVertexPair k) := by
  obtain ⟨j,sub⟩ := mem_iUnion.mp actual
  change ({a,d}:Set L)⊆originalPhysicalFanStencilLabels W j at sub
  have noOne (v : L) (h : ({a,d}:Set L)⊆{v}) : False :=
    ne ((mem_singleton_iff.mp (h (Or.inl rfl))).trans (mem_singleton_iff.mp (h (Or.inr (mem_singleton d)))).symm)
  rcases j with v | (⟨i,b⟩ | (f | (k | ⟨k,b⟩)))
  · exact (noOne (nativeFanVertex v) sub).elim
  · rw [actualFan_wire_pair_reads_its_exact_original_half_stencil] at sub
    exact Or.inl ⟨i,b,same_pair_subset_pair_and_its_distinct_labels ne sub⟩
  · exact (noOne (nativeFanCentre f) sub).elim
  · rw [actualFan_radial_vertex_pair_reads_its_exact_original_spoke_stencil] at sub
    exact Or.inr (Or.inr ⟨k,same_pair_subset_pair_and_its_distinct_labels ne sub⟩)
  · rw [actualFan_triangle_labels_read_exactly_the_original_physical_stencil] at sub
    have h := sub (show a∈({a,d}:Set L) from Or.inl rfl)
    have j := sub (show d∈({a,d}:Set L) from Or.inr (mem_singleton d))
    rw [actualFanTriangleLabels] at h j
    let c := nativeFanCentre (G:=G) k.val.1
    let m := nativeFanMidpoint (F:=F) k.val.2
    let v := nativeFanVertex (F:=F) (W.trueHalfEndpoint k.val.2 b)
    change a=c ∨ a=m ∨ a=v at h
    change d=c ∨ d=m ∨ d=v at j
    change (∃ (i : ↥G.edge) (s : Bool),({a,d}:Set L)=actualFanWirePair (F:=F) W i s) ∨
      (∃ k : OriginalPhysicalFanRimEdge F G,({a,d}:Set L)=actualFanRadialWirePair k) ∨
      (∃ k : OriginalPhysicalFanRimVertex F G,({a,d}:Set L)=actualFanRadialVertexPair k)
    have swap (x y : L) : ({x,y}:Set L)={y,x} := by ext z; simp only [mem_insert_iff,mem_singleton_iff,or_comm]
    rcases h with h|h|h <;> rcases j with j|j|j
    · exact (ne (h.trans j.symm)).elim
    · exact Or.inr (Or.inl ⟨k,by rw [h,j]; rfl⟩)
    · exact Or.inr (Or.inr ⟨actualFanEndpointOnItsOwnRim W k b,by rw [h,j]; rfl⟩)
    · exact Or.inr (Or.inl ⟨k,by rw [h,j]; exact swap m c⟩)
    · exact (ne (h.trans j.symm)).elim
    · exact Or.inl ⟨k.val.2,b,by rw [h,j]; rfl⟩
    · exact Or.inr (Or.inr ⟨actualFanEndpointOnItsOwnRim W k b,by rw [h,j]; exact swap v c⟩)
    · exact Or.inl ⟨k.val.2,b,by rw [h,j]; exact swap v m⟩
    · exact (ne (h.trans j.symm)).elim

#print axioms each_actual_three_distinct_label_fan_simplex_is_one_true_physical_face_and_halfwire_triangle
#print axioms each_actual_two_distinct_label_fan_simplex_is_a_physical_halfwire_or_one_of_its_true_radial_spokes
#print axioms ActualNativeAngularWireCatalogue.trueVertex_mem_closure_iff_it_is_its_own_unique_half_endpoint
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
