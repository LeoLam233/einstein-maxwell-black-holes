import C30RSeatSpin.OriginalPhysicalEveryActualSimplicialEdgeOfTheSameAngularFanHasExactlyTwoTrueIncidentTrianglesR3
import C30RSeatSpin.OriginalPhysicalTheConnectedOriginalAngularTriangulationHasItsOwnConnectedPrimalGraphAndExactUnorientedEdgeSignsR2
import C30RSeatSpin.OriginalPhysicalTheSameConnectedAngularSurfaceStaysPreconnectedAfterDeletingEveryFiniteSetOfActualPointsR2

/-! Closed triangle carriers meet outside the actual finitely many
vertices exactly across their shared recorded edges. The original
surface minus those same vertices is still connected. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Topology
open scoped Topology Manifold
noncomputable section
set_option autoImplicit false

variable {X K : Type*} [TopologicalSpace X]
variable (R : ActualOriginalAngularFiniteSimplicialRealization K X)

abbrev ActualOriginalAngularFiniteSimplicialRealization.NativeClosedTriangle :=
  {T : Set K // R.actualNativeClosedTriangle T}

def ActualOriginalAngularFiniteSimplicialRealization.nativePhysicalVertexSet : Set X :=
  range (fun i : R.ActiveVertex=>R.actualPhysicallyNamedVertex i.val i.property)

def ActualOriginalAngularFiniteSimplicialRealization.nativeTriangleCarrier (t : R.NativeClosedTriangle) : Set X :=
  (fun x=>(R.sameCarrier x).val) ⁻¹' actualNativeAngularCoordinateSimplex t.val

def ActualOriginalAngularFiniteSimplicialRealization.nativeTriangleDualAdjacent
    (t u : R.NativeClosedTriangle) : Prop :=
  ∃ e : R.RealUnorientedEdge,e.val⊆t.val ∧ e.val⊆u.val

theorem ActualOriginalAngularFiniteSimplicialRealization.the_genuine_native_triangle_carrier_is_closed
    (t : R.NativeClosedTriangle) : IsClosed (R.nativeTriangleCarrier t) := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  have cont : Continuous (fun x=>(R.sameCarrier x).val) := continuous_subtype_val.comp R.sameCarrier.continuous
  apply IsClosed.preimage cont
  rw [the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support]
  let A := ⋂ i : K,(fun a : K→ℝ=>a i) ⁻¹' Ici (0:ℝ)
  let B := {a : K→ℝ | ∑ i,a i=1}
  let C := ⋂ (i : K) (_ : i∉t.val),{a : K→ℝ | a i=0}
  have coA : IsClosed A := isClosed_iInter (fun i=>isClosed_Ici.preimage (continuous_apply i))
  have coB : IsClosed B := isClosed_eq (continuous_finset_sum _ (fun i _=>continuous_apply i)) continuous_const
  have coC : IsClosed C := isClosed_iInter (fun i=>isClosed_iInter (fun _=>isClosed_eq (continuous_apply i) continuous_const))
  have eq : {a : K→ℝ | (∀i,0≤a i) ∧ (∑i,a i)=1 ∧ ∀i∉t.val,a i=0}=A∩(B∩C) := by
    ext x
    simp only [A,B,C,mem_setOf_eq,mem_inter_iff,mem_iInter,mem_preimage,mem_Ici]
  rw [eq]
  exact coA.inter (coB.inter coC)

theorem ActualOriginalAngularFiniteSimplicialRealization.an_actual_point_off_all_native_vertices_has_two_different_positive_true_labels
    {x : X} (off : x∉R.nativePhysicalVertexSet) :
    ∃ a b : K,a≠b ∧ 0<(R.sameCarrier x).val a ∧ 0<(R.sameCarrier x).val b := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  let w := (R.sameCarrier x).val
  obtain ⟨a,pa⟩ := R.every_actual_original_angular_point_belongs_to_a_true_positive_label_open_star x
  have ap : 0<w a := pa
  by_cases some : ∃ b,b≠a∧0<w b
  · obtain ⟨b,ne,bp⟩ := some
    exact ⟨a,b,ne.symm,ap,bp⟩
  · obtain ⟨t,ht⟩ := mem_iUnion.mp (R.sameCarrier x).property
    obtain ⟨_,loc⟩ := mem_iUnion.mp ht
    have read := (Set.ext_iff.mp
      (the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support t) w).1 loc
    have zero (b : K) (ba : b≠a) : w b=0 :=
      le_antisymm (le_of_not_gt (fun h=>some ⟨b,ba,h⟩)) (read.1 b)
    have one : w a=1 := by
      have sum := read.2.1
      rwa [Finset.sum_eq_single a (fun b _ d=>zero b d) (fun h=>(h (Finset.mem_univ a)).elim)] at sum
    have unit : w=actualNativeWireCoordinateUnit a := by
      funext b
      by_cases eq : b=a
      · subst b
        rw [actualNativeWireCoordinateUnit_self]
        exact one
      · rw [actualNativeWireCoordinateUnit_of_ne eq]
        exact zero b eq
    have has : ({a}:Set K)∈R.complex :=
      R.the_labels_positive_at_a_single_actual_original_point_are_all_on_one_true_recorded_face x {a}
        (fun _ h=>(mem_singleton_iff.mp h).symm ▸ pa)
    have physical : R.actualPhysicallyNamedVertex a has=x :=
      R.sameCarrier.injective (Subtype.ext ((R.exact_original_vertex_weight a has).trans unit.symm))
    exact (off ⟨⟨a,has⟩,physical⟩).elim

theorem ActualOriginalAngularFiniteSimplicialRealization.every_true_triangle_has_an_actual_point_off_all_native_vertices
    (t : R.NativeClosedTriangle) : ∃ x∈R.nativeTriangleCarrier t,x∉R.nativePhysicalVertexSet := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  obtain ⟨a,b,c,ab,ac,bc,tEq⟩ := t.property.2
  let v (i : K) := (1/3:ℝ)*(actualNativeWireCoordinateUnit a i+actualNativeWireCoordinateUnit b i+
    actualNativeWireCoordinateUnit c i)
  have nn (j i : K) : 0≤actualNativeWireCoordinateUnit j i := by
    unfold actualNativeWireCoordinateUnit
    split_ifs <;> norm_num
  have unit (j : K) : (∑ i,actualNativeWireCoordinateUnit j i)=1 := by
    rw [Finset.sum_eq_single j]
    · exact actualNativeWireCoordinateUnit_self j
    · intro i _ h
      exact actualNativeWireCoordinateUnit_of_ne h
    · simp
  have wa : v a=1/3 := by
    dsimp [v]
    rw [actualNativeWireCoordinateUnit_self,actualNativeWireCoordinateUnit_of_ne ab,actualNativeWireCoordinateUnit_of_ne ac]
    ring
  have wb : v b=1/3 := by
    dsimp [v]
    rw [actualNativeWireCoordinateUnit_of_ne ab.symm,actualNativeWireCoordinateUnit_self,actualNativeWireCoordinateUnit_of_ne bc]
    ring
  have shape : v∈actualNativeAngularCoordinateSimplex t.val := by
    rw [the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support]
    refine ⟨fun z=>mul_nonneg (by norm_num) (add_nonneg (add_nonneg (nn a z) (nn b z)) (nn c z)),?_ ,?_⟩
    · simp only [v,← Finset.mul_sum,Finset.sum_add_distrib,unit]
      norm_num
    · intro i off
      have na : i≠a := fun h=>off (tEq.symm ▸ Or.inl h)
      have nb : i≠b := fun h=>off (tEq.symm ▸ Or.inr (Or.inl h))
      have nc : i≠c := fun h=>off (tEq.symm ▸ Or.inr (Or.inr h))
      simp [v,actualNativeWireCoordinateUnit_of_ne na,actualNativeWireCoordinateUnit_of_ne nb,
        actualNativeWireCoordinateUnit_of_ne nc]
  let w : ⋃ T∈R.complex,actualNativeAngularCoordinateSimplex T :=
    ⟨v,mem_iUnion.mpr ⟨t.val,mem_iUnion.mpr ⟨t.property.1,shape⟩⟩⟩
  let x := R.sameCarrier.symm w
  have eq : (R.sameCarrier x).val=v := congrArg Subtype.val (R.sameCarrier.apply_symm_apply w)
  refine ⟨x,(show (R.sameCarrier x).val∈actualNativeAngularCoordinateSimplex t.val from eq.symm ▸ shape),?_⟩
  rintro ⟨j,atJ⟩
  have vertex : v=actualNativeWireCoordinateUnit j.val :=
    eq.symm.trans ((congrArg (fun x=>(R.sameCarrier x).val) atJ).symm.trans
      (R.exact_original_vertex_weight j.val j.property))
  have aa : a=j.val := by
    by_contra no
    have zero := congrFun vertex a
    rw [wa,actualNativeWireCoordinateUnit_of_ne no] at zero
    norm_num at zero
  have bb : b=j.val := by
    by_contra no
    have zero := congrFun vertex b
    rw [wb,actualNativeWireCoordinateUnit_of_ne no] at zero
    norm_num at zero
  exact ab (aa.trans bb.symm)

theorem ActualOriginalAngularFiniteSimplicialRealization.every_actual_nonvertex_point_lies_in_one_of_its_true_closed_triangles
    (edgeInTriangle : ∀ e : R.RealUnorientedEdge,∃ t : R.NativeClosedTriangle,e.val⊆t.val)
    {x : X} (off : x∉R.nativePhysicalVertexSet) :
    ∃ t : R.NativeClosedTriangle,x∈R.nativeTriangleCarrier t := by
  classical
  letI : Finite K := R.labelsFinite
  letI : Fintype K := Fintype.ofFinite K
  let w := (R.sameCarrier x).val
  let Pos := {i | 0<w i}
  have isPos : Pos∈R.complex :=
    R.the_labels_positive_at_a_single_actual_original_point_are_all_on_one_true_recorded_face x Pos (fun _ h=>h)
  obtain ⟨D,d0⟩ := mem_iUnion.mp (R.sameCarrier x).property
  obtain ⟨_,inD⟩ := mem_iUnion.mp d0
  have price := (Set.ext_iff.mp
    (the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support D) w).1 inD
  have toSimplex (D : Set K) (h : Pos⊆D) : w∈actualNativeAngularCoordinateSimplex D := by
    rw [the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support]
    exact ⟨price.1,price.2.1,fun i off=>le_antisymm
      (le_of_not_gt (fun h0=>off (h h0))) (price.1 i)⟩
  obtain ⟨a,b,ab,ap,bp⟩ := R.an_actual_point_off_all_native_vertices_has_two_different_positive_true_labels off
  have pa : a∈Pos := ap
  have pb : b∈Pos := bp
  have pair : ({a,b}:Set K)⊆Pos := fun _ h=>h.elim (fun eq=>eq.symm ▸ pa)
    (fun eq=>(mem_singleton_iff.mp eq).symm ▸ pb)
  by_cases known : Pos⊆{a,b}
  · let e : R.RealUnorientedEdge := ⟨{a,b},R.everyFacePresent Pos isPos _ pair,a,b,ab,rfl⟩
    obtain ⟨t,h⟩ := edgeInTriangle e
    exact ⟨t,toSimplex t.val (known.trans h)⟩
  · obtain ⟨c,pc,nePair⟩ := not_subset.mp known
    have ac : a≠c := fun eq=>nePair (Or.inl eq.symm)
    have bc : b≠c := fun eq=>nePair (Or.inr (mem_singleton_iff.mpr eq.symm))
    obtain ⟨i,j,k,sub⟩ := R.atMostTwoDimensional Pos isPos
    have ia := sub pa
    have ib := sub pb
    have ic := sub pc
    have same : ({a,b,c}:Set K)={i,j,k} := by
      ext z
      simp only [mem_insert_iff,mem_singleton_iff] at *
      grind
    have tri : Pos={a,b,c} := subset_antisymm (same.symm ▸ sub) (fun _ h=>
      h.elim (fun eq=>eq.symm ▸ pa) (fun h=>h.elim (fun eq=>eq.symm ▸ pb)
      (fun eq=>(mem_singleton_iff.mp eq).symm ▸ pc)))
    let t : R.NativeClosedTriangle := ⟨Pos,isPos,a,b,c,ab,ac,bc,tri⟩
    exact ⟨t,toSimplex Pos Subset.rfl⟩

theorem ActualOriginalAngularFiniteSimplicialRealization.the_same_closed_original_triangle_carriers_have_connected_dual_graph_through_actual_whole_edges
    [T2Space X] [PreconnectedSpace X] [ChartedSpace OriginalNativeAnglePlane X]
    (edgeInTriangle : ∀ e : R.RealUnorientedEdge,∃ t : R.NativeClosedTriangle,e.val⊆t.val)
    (i j : R.NativeClosedTriangle) : Relation.EqvGen R.nativeTriangleDualAdjacent i j := by
  classical
  let U := R.nativePhysicalVertexSetᶜ
  letI : Finite K := R.labelsFinite
  letI : Finite R.ActiveVertex := inferInstance
  have Vf : R.nativePhysicalVertexSet.Finite := Set.finite_range _
  have pre : IsPreconnected U :=
    the_same_connected_original_angular_surface_remains_preconnected_after_deleting_any_finite_set_of_actual_vertices
      R.nativePhysicalVertexSet Vf
  have uo : IsOpen U := Vf.isClosed.isOpen_compl
  let I := R.NativeClosedTriangle
  letI : Finite I := R.finiteComplex.subset (fun _ h=>h.1)
  let Reached : Set I := {t | Relation.EqvGen R.nativeTriangleDualAdjacent i t}
  let L := ⋃ t∈Reached,R.nativeTriangleCarrier t
  let Rr := ⋃ t∈Reachedᶜ,R.nativeTriangleCarrier t
  have lc : IsClosed L := (Set.toFinite Reached).isClosed_biUnion (fun t _=>R.the_genuine_native_triangle_carrier_is_closed t)
  have rc : IsClosed Rr := (Set.toFinite Reachedᶜ).isClosed_biUnion (fun t _=>R.the_genuine_native_triangle_carrier_is_closed t)
  have cover : U⊆L∪Rr := by
    intro x hx
    obtain ⟨t,hit⟩ := R.every_actual_nonvertex_point_lies_in_one_of_its_true_closed_triangles edgeInTriangle hx
    by_cases tR : t∈Reached
    · exact Or.inl (mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨tR,hit⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨tR,hit⟩⟩)
  have shared (x : X) (hx : x∈U) (t u : I) (ht : x∈R.nativeTriangleCarrier t)
      (hu : x∈R.nativeTriangleCarrier u) : R.nativeTriangleDualAdjacent t u := by
    letI : Fintype K := Fintype.ofFinite K
    let v := (R.sameCarrier x).val
    obtain ⟨a,b,ab,va,vb⟩ := R.an_actual_point_off_all_native_vertices_has_two_different_positive_true_labels hx
    have atFace (f : I) (z : x∈R.nativeTriangleCarrier f) (k : K) (h : 0<v k) : k∈f.val := by
      have read := (Set.ext_iff.mp
        (the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support f.val) v).1 z
      by_contra no
      rw [read.2.2 k no] at h
      exact lt_irrefl _ h
    have inside (f : I) (hf : x∈R.nativeTriangleCarrier f) : ({a,b}:Set K)⊆f.val :=
      fun _ e=>e.elim (fun q=>q.symm ▸ atFace f hf a va)
        (fun q=>(mem_singleton_iff.mp q).symm ▸ atFace f hf b vb)
    exact ⟨⟨{a,b},R.everyFacePresent t.val t.property.1 _ (inside t ht),a,b,ab,rfl⟩,inside t ht,inside u hu⟩
  have noBoth (x : X) (h : x∈U) (l : x∈L) (r : x∈Rr) : False := by
    obtain ⟨t,tl⟩ := mem_iUnion.mp l
    obtain ⟨reach,atT⟩ := mem_iUnion.mp tl
    obtain ⟨u,ur⟩ := mem_iUnion.mp r
    obtain ⟨no,atU⟩ := mem_iUnion.mp ur
    exact no (Relation.EqvGen.trans _ _ _ reach (Relation.EqvGen.rel _ _ (shared x h t u atT atU)))
  let A := U∩Rrᶜ
  let B := U∩Lᶜ
  have ao : IsOpen A := uo.inter rc.isOpen_compl
  have bo : IsOpen B := uo.inter lc.isOpen_compl
  have dis : Disjoint A B := Set.disjoint_left.mpr (fun _ a b=>(cover a.1).elim b.2 a.2)
  have cov : U⊆A∪B := by
    intro x hx
    rcases cover hx with l|r
    · exact Or.inl ⟨hx,fun h=>noBoth x hx l h⟩
    · exact Or.inr ⟨hx,fun h=>noBoth x hx h r⟩
  obtain ⟨x,xi,xoff⟩ := R.every_true_triangle_has_an_actual_point_off_all_native_vertices i
  have l : x∈L := mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Relation.EqvGen.refl i,xi⟩⟩
  have all := pre.subset_left_of_subset_union ao bo dis cov ⟨x,xoff,xoff,fun r=>noBoth x xoff l r⟩
  by_contra no
  obtain ⟨y,yj,yoff⟩ := R.every_true_triangle_has_an_actual_point_off_all_native_vertices j
  exact (all yoff).2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨no,yj⟩⟩)

#print axioms ActualOriginalAngularFiniteSimplicialRealization.every_actual_nonvertex_point_lies_in_one_of_its_true_closed_triangles
#print axioms ActualOriginalAngularFiniteSimplicialRealization.the_same_closed_original_triangle_carriers_have_connected_dual_graph_through_actual_whole_edges
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
