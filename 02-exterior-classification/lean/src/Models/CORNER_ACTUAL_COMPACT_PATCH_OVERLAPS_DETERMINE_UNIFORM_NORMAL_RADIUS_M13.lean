import TOD2_CORNER_ACTUAL_ONE_PERIOD_BUFFERED_MISSING_LABEL_ROOMS_M13

/-! The compact old-origin region and artificial subpatches admit a finite
relatively compact shrinking; on each of their closed overlaps a genuinely
open compatibility room around the zero section already contains a full
uniform normal square. No uniform affine/geodesic radius is assumed. -/
namespace EMClassification.WedgeEdge
open Set Filter Topology Metric
noncomputable section
set_option autoImplicit false
variable {X:Type*} [TopologicalSpace X]
variable {I:Type*}

theorem gnc_actual_compact_label_overlap_has_a_common_normal_square
    (K:Set X) (c:IsCompact K) (U:Set (X×(ℝ×ℝ))) (o:IsOpen U)
    (zero:∀y∈K,(y,((0:ℝ),0))∈U) :
    ∃ε>0,∀y∈K,∀A B:ℝ,|A|<ε→|B|<ε→(y,(A,B))∈U := by
  have inc:K ×ˢ ({((0:ℝ),0)}:Set (ℝ×ℝ))⊆U:=by
    rintro ⟨y,z⟩ ⟨hY,hZ⟩
    rcases (Set.mem_singleton_iff.mp hZ) with rfl
    exact zero y hY
  obtain ⟨S,W,_,w,ks,zw,room⟩:=generalized_tube_lemma c isCompact_singleton o inc
  obtain ⟨e,pos,ball⟩:=Metric.mem_nhds_iff.mp (w.mem_nhds (zw (Set.mem_singleton _)))
  refine ⟨e,pos,fun _ hy a b ha hb=>room ⟨ks hy,ball ?_⟩⟩
  simpa only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] using And.intro ha hb

theorem gnc_actual_finite_relatively_compact_label_chart_shrinking
    [T2Space X] [LocallyCompactSpace X] (K:Set X) (c:IsCompact K)
    (D:I→Set X) (op:∀i,IsOpen (D i)) (covered:K⊆⋃i,D i) :
    ∃idx:K→I,∃V:K→Set X,∃J:Finset K,
      (∀x,IsOpen (V x)∧x.val∈V x∧closure (V x)⊆D (idx x)∧IsCompact (closure (V x)))∧
      K⊆⋃i∈J,V i := by
  classical
  have chooseI (x:K):∃i:I,x.val∈D i:=mem_iUnion.mp (covered x.property)
  choose idx mem using chooseI
  have shrink (x:K):∃O:Set X,IsOpen O∧x.val∈O∧closure O⊆D (idx x)∧IsCompact (closure O):=by
    have sub:({x.val}:Set X)⊆D (idx x):=singleton_subset_iff.mpr (mem x)
    obtain ⟨V,a,b,d,e⟩:=exists_open_between_and_isCompact_closure isCompact_singleton (op _) sub
    exact ⟨V,a,b (mem_singleton _),d,e⟩
  choose V hV using shrink
  have h:K⊆⋃x:K,V x:=fun y hy=>mem_iUnion.mpr ⟨⟨y,hy⟩,(hV ⟨y,hy⟩).2.1⟩
  obtain ⟨J,C⟩:=c.elim_finite_subcover V (fun x=>(hV x).1) h
  exact ⟨idx,V,J,hV,C⟩

theorem gnc_actual_finite_closed_chart_overlaps_have_one_strict_normal_width
    [T2Space X] (J:Finset I) (V:I→Set X) (compact:∀i∈J,IsCompact (closure (V i)))
    (U:I→I→Set (X×(ℝ×ℝ))) (openU:∀i∈J,∀j∈J,IsOpen (U i j))
    (zero:∀i∈J,∀j∈J,∀y∈closure (V i)∩closure (V j),(y,((0:ℝ),0))∈U i j) :
    ∃ε>0,∀i∈J,∀j∈J,∀y∈closure (V i)∩closure (V j),∀A B:ℝ,
      |A|<ε→|B|<ε→(y,(A,B))∈U i j := by
  classical
  let D:=J ×ˢ J
  have each (p:{z:I×I // z∈D}):∃ε>0,∀y∈closure (V p.val.1)∩closure (V p.val.2),∀A B:ℝ,
      |A|<ε→|B|<ε→(y,(A,B))∈U p.val.1 p.val.2:=by
    obtain ⟨a,b⟩:=Finset.mem_product.mp p.property
    apply gnc_actual_compact_label_overlap_has_a_common_normal_square
    · exact (compact _ a).inter_right isClosed_closure
    · exact openU _ a _ b
    · exact zero _ a _ b
  choose width pos inside using each
  have bound (L:Finset {z:I×I // z∈D}) : ∃ε>0,∀p∈L,ε≤width p:=by
    induction L using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | insert p s hn ih =>
      obtain ⟨e,eo,le⟩:=ih
      refine ⟨min e (width p),lt_min eo (pos p),?_⟩
      intro q h
      rcases Finset.mem_insert.mp h with rfl|qs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (le q qs)
  obtain ⟨e,eo,le⟩:=bound Finset.univ
  refine ⟨e,eo,?_⟩
  intro i hi j hj y hy a b ha hb
  let p:{z:I×I // z∈D}:=⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩⟩
  exact inside p y hy a b (ha.trans_le (le p (Finset.mem_univ _))) (hb.trans_le (le p (Finset.mem_univ _)))
end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_compact_label_overlap_has_a_common_normal_square
#print axioms EMClassification.WedgeEdge.gnc_actual_finite_relatively_compact_label_chart_shrinking
#print axioms EMClassification.WedgeEdge.gnc_actual_finite_closed_chart_overlaps_have_one_strict_normal_width
