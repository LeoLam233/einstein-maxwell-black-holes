import C30RSeatSpin.OriginalPhysicalTheEntireActualChartedAngularFaceHasOneFiniteExactVerticalFrontierRosterR2

/-! Every actual point of an open original angular face strictly between
two successive marked horizontal coordinates has real frontier immediately
above and below on its own vertical fibre. The two bounding values are
the nearest of the finite actual crossing graphs, not imposed boundaries.
This uses compact closure and the exact frontier roster of the same face.
-/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "E" => OriginalNativeAnglePlane

private theorem the_same_original_vertical_segment_meets_the_actual_open_facial_frontier
    (V : Set E) (Vo : IsOpen V) (x : ℝ) {J : Set ℝ} (Jp : IsPreconnected J)
    {u v : ℝ} (uj : u∈J) (vj : v∈J) (inside : (x,u)∈V) (outside : (x,v)∉closure V) :
    ∃ y∈J,(x,y)∈frontier V := by
  classical
  let g (t : ℝ) : E := (x,t)
  have cg : Continuous g := continuous_const.prodMk continuous_id
  let A := g ⁻¹' V
  let B := g ⁻¹' (closure V)ᶜ
  have Ao : IsOpen A := Vo.preimage cg
  have Bo : IsOpen B := isClosed_closure.isOpen_compl.preimage cg
  have dis : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro t ha hb
    exact hb (subset_closure ha)
  by_contra! none
  have all : J⊆A∪B := by
    intro t ht
    by_cases h : g t∈V
    · exact Or.inl h
    · right
      intro clo
      exact none t ht ⟨clo,fun inter=>h (interior_subset inter)⟩
  have left := Jp.subset_left_of_subset_union Ao Bo dis all ⟨u,uj,inside⟩
  exact outside (subset_closure (left vj))

private theorem any_actual_planar_face_point_has_its_own_real_frontier_strictly_above_and_below
    (V : Set E) (Vo : IsOpen V) (K : IsCompact (closure V)) (p : E) (hp : p∈V) :
    (∃ t<p.2,(p.1,t)∈frontier V) ∧ ∃ t>p.2,(p.1,t)∈frontier V := by
  have compact : IsCompact (Prod.snd '' closure V) := K.image continuous_snd
  obtain ⟨l,lo⟩ := compact.bddBelow
  obtain ⟨h,hi⟩ := compact.bddAbove
  have noFace : p∉frontier V := fun H=>H.2 (Vo.interior_eq.symm ▸ hp)
  let a := min l p.2-1
  let b := max h p.2+1
  have ap : a<p.2 := by dsimp [a]; linarith only [min_le_right l p.2]
  have bp : p.2<b := by dsimp [b]; linarith only [le_max_right h p.2]
  have notA : (p.1,a)∉closure V := by
    intro hA
    have bound := lo (show a∈Prod.snd '' closure V from ⟨(p.1,a),hA,rfl⟩)
    dsimp [a] at bound
    linarith only [bound,min_le_left l p.2]
  have notB : (p.1,b)∉closure V := by
    intro hB
    have bound := hi (show b∈Prod.snd '' closure V from ⟨(p.1,b),hB,rfl⟩)
    dsimp [b] at bound
    linarith only [bound,le_max_left h p.2]
  obtain ⟨loY,loJ,loFront⟩ := the_same_original_vertical_segment_meets_the_actual_open_facial_frontier
    V Vo p.1 isPreconnected_Icc (u:=p.2) (v:=a) ⟨ap.le,le_rfl⟩ ⟨le_rfl,ap.le⟩ hp notA
  obtain ⟨hiY,hiJ,hiFront⟩ := the_same_original_vertical_segment_meets_the_actual_open_facial_frontier
    V Vo p.1 isPreconnected_Icc (u:=p.2) (v:=b) ⟨le_rfl,bp.le⟩ ⟨bp.le,le_rfl⟩ hp notB
  have nLo : loY≠p.2 := by
    intro e
    apply noFace
    change (p.1,p.2)∈frontier V
    rwa [e] at loFront
  have nHi : p.2≠hiY := by
    intro e
    apply noFace
    change (p.1,p.2)∈frontier V
    rwa [←e] at hiFront
  exact ⟨⟨loY,lt_of_le_of_ne loJ.2 nLo,loFront⟩,⟨hiY,lt_of_le_of_ne hiJ.1 nHi,hiFront⟩⟩

def ActualProjectedAngularFaceRoster.actualVerticalMark
    {X : Type*} [TopologicalSpace X] {F : Set X} (R : ActualProjectedAngularFaceRoster F) : Set ℝ :=
  Prod.fst '' R.vertex ∪ ⋃g∈R.graphs,({g.lo,g.hi} : Set ℝ)

theorem ActualProjectedAngularFaceRoster.actual_vertical_marks_are_finite
    {X : Type*} [TopologicalSpace X] {F : Set X} (R : ActualProjectedAngularFaceRoster F) :
    R.actualVerticalMark.Finite :=
  (R.finiteVertex.image Prod.fst).union
    (R.finiteGraphs.biUnion fun g _=>(Set.finite_singleton g.hi).insert g.lo)

def ActualClosedProjectedPhysicalContourArc.depthInSlab
    (g : ActualClosedProjectedPhysicalContourArc) (a b : ℝ)
    (lower : g.lo≤a) (upper : b≤g.hi) : C(Icc a b,ℝ) :=
  ⟨fun t=>g.height ⟨t.val,lower.trans t.property.1,t.property.2.trans upper⟩,
    g.height.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

theorem ActualProjectedAngularFaceRoster.the_same_true_frontier_of_each_open_slab_is_exactly_its_old_crossing_graphs
    {X : Type*} [TopologicalSpace X] {F : Set X} (R : ActualProjectedAngularFaceRoster F)
    (a b : ℝ) (gap : Disjoint (Ioo a b) R.actualVerticalMark)
    (x : Icc a b) (inside : x.val∈Ioo a b) (y : ℝ) :
    (x.val,y)∈frontier (R.read '' F) ↔
      ∃g∈R.graphs,∃ (l : g.lo≤a) (h : b≤g.hi),y=g.depthInSlab a b l h x := by
  rw [R.genuine]
  constructor
  · rintro (v|g)
    · exact (Set.disjoint_left.mp gap inside (Or.inl ⟨(x.val,y),v,rfl⟩)).elim
    · obtain ⟨r,hr⟩ := mem_iUnion.mp g
      obtain ⟨rG,z,hz⟩ := mem_iUnion.mp hr
      have zx : z.val=x.val := congrArg Prod.fst hz
      have low : r.lo≤a := by
        by_contra! h
        exact Set.disjoint_left.mp gap ⟨h,(z.property.1.trans_eq zx).trans_lt inside.2⟩
          (Or.inr (mem_iUnion.mpr ⟨r,mem_iUnion.mpr ⟨rG,mem_insert _ _⟩⟩))
      have high : b≤r.hi := by
        by_contra! h
        exact Set.disjoint_left.mp gap ⟨inside.1.trans_le (zx ▸ z.property.2),h⟩
          (Or.inr (mem_iUnion.mpr ⟨r,mem_iUnion.mpr ⟨rG,mem_insert_of_mem _ (mem_singleton _)⟩⟩))
      have z_eq : z=⟨x.val,low.trans x.property.1,x.property.2.trans high⟩ := Subtype.ext zx
      refine ⟨r,rG,low,high,?_⟩
      exact (congrArg Prod.snd hz).symm.trans (congrArg r.height z_eq)
  · rintro ⟨r,hr,low,high,h⟩
    exact Or.inr (mem_iUnion.mpr ⟨r,mem_iUnion.mpr ⟨hr,
      ⟨⟨x.val,low.trans x.property.1,x.property.2.trans high⟩,Prod.ext rfl h.symm⟩⟩⟩)

theorem ActualProjectedAngularFaceRoster.every_actual_point_in_a_mark_free_slab_has_its_own_nearest_two_boundary_graphs
    {X : Type*} [TopologicalSpace X] {F : Set X} (R : ActualProjectedAngularFaceRoster F)
    (a b : ℝ) (gap : Disjoint (Ioo a b) R.actualVerticalMark)
    (x : Icc a b) (inside : x.val∈Ioo a b) (y : ℝ) (p : (x.val,y)∈R.read '' F) :
    ∃ l∈R.graphs,∃ h∈R.graphs,
      ∃ (la : l.lo≤a) (lb : b≤l.hi) (ha : h.lo≤a) (hb : b≤h.hi),
        l.depthInSlab a b la lb x<y ∧ y<h.depthInSlab a b ha hb x ∧
        ∀ g∈R.graphs,∀ (g₀ : g.lo≤a) (g₁ : b≤g.hi),
          g.depthInSlab a b g₀ g₁ x≤l.depthInSlab a b la lb x ∨
            h.depthInSlab a b ha hb x≤g.depthInSlab a b g₀ g₁ x := by
  classical
  let V := R.read '' F
  let G := {g | g∈R.graphs ∧ g.lo≤a ∧ b≤g.hi}
  have Gf : G.Finite := R.finiteGraphs.subset (fun _ h=>h.1)
  let value (g : G) : ℝ := g.val.depthInSlab a b g.property.2.1 g.property.2.2 x
  let T := range value
  letI : Fintype G := Gf.fintype
  have Tf : T.Finite := Set.finite_range value
  have fEq (t : ℝ) : (x.val,t)∈frontier V↔t∈T := by
    change (x.val,t)∈frontier (R.read '' F)↔t∈T
    rw [R.the_same_true_frontier_of_each_open_slab_is_exactly_its_old_crossing_graphs a b gap x inside]
    exact ⟨fun ⟨g,gg,l,h,eq⟩=>⟨⟨g,gg,l,h⟩,eq.symm⟩,
      fun ⟨g,eq⟩=>⟨g.val,g.property.1,g.property.2.1,g.property.2.2,eq.symm⟩⟩
  obtain ⟨⟨lo,lt,lh⟩,hi,gt,hh⟩ :=
    any_actual_planar_face_point_has_its_own_real_frontier_strictly_above_and_below
      V R.openImage R.compactClosure (x.val,y) p
  let L := Tf.toFinset.filter fun t=>t<y
  let H := Tf.toFinset.filter fun t=>y<t
  have Ln : L.Nonempty := ⟨lo,Finset.mem_filter.mpr ⟨Tf.mem_toFinset.mpr ((fEq lo).mp lh),lt⟩⟩
  have Hn : H.Nonempty := ⟨hi,Finset.mem_filter.mpr ⟨Tf.mem_toFinset.mpr ((fEq hi).mp hh),gt⟩⟩
  let u := L.max' Ln
  let v := H.min' Hn
  obtain ⟨uT,uy⟩ := Finset.mem_filter.mp (Finset.max'_mem L Ln)
  obtain ⟨vT,yv⟩ := Finset.mem_filter.mp (Finset.min'_mem H Hn)
  obtain ⟨l,ul⟩ := Tf.mem_toFinset.mp uT
  obtain ⟨h,vh⟩ := Tf.mem_toFinset.mp vT
  refine ⟨l.val,l.property.1,h.val,h.property.1,l.property.2.1,l.property.2.2,h.property.2.1,h.property.2.2,
    ul.trans_lt uy,yv.trans_eq vh.symm,?_⟩
  intro g gG ga gb
  let d : G := ⟨g,gG,ga,gb⟩
  have dT : value d∈T := ⟨d,rfl⟩
  have dy : value d≠y := by
    intro all
    have frontier := (fEq y).2 (all ▸ dT)
    exact frontier.2 (R.openImage.interior_eq.symm ▸ p)
  rcases lt_or_gt_of_ne dy with lower|higher
  · exact Or.inl ((Finset.le_max' L (value d) (Finset.mem_filter.mpr ⟨Tf.mem_toFinset.mpr dT,lower⟩)).trans_eq ul.symm)
  · exact Or.inr (vh.trans_le (Finset.min'_le H (value d) (Finset.mem_filter.mpr ⟨Tf.mem_toFinset.mpr dT,higher⟩)))

#print axioms ActualProjectedAngularFaceRoster.actual_vertical_marks_are_finite
#print axioms ActualProjectedAngularFaceRoster.every_actual_point_in_a_mark_free_slab_has_its_own_nearest_two_boundary_graphs
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

