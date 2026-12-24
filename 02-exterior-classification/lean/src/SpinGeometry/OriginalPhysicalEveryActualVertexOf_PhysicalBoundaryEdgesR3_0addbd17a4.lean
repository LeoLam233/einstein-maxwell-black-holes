import C30RSeatSpin.OriginalPhysicalTheSameRoundAngularCellBoundaryHasItsNativeRealLocalOpenChartR2
import C30RSeatSpin.OriginalPhysicalTheSameEmbeddedAngularEdgeHasPreconnectedInteriorInAnArbitrarilySmallRoomOfAnyClosurePointR2
import C30RSeatSpin.OriginalPhysicalEachNativeAngularGraphEdgeIsAttachedAsAWholeOrMissesTheSameActualClosedFaceBoundaryR5

/-! At an actual angle vertex on the circular frontier, choose its
intrinsic real chart off every other vertex and every edge not reaching
it. Its two sides lie in two distinct edges of the same graph; the
interval topology of each physical edge forbids occupying both sides. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Metric
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X] [T2Space X] {S W : Set X}

theorem ActualNativePhysicalAngularSkeletonGraph.every_vertex_on_the_same_actual_round_cell_frontier_has_exactly_two_distinct_incident_native_boundary_edges
    (G : ActualNativePhysicalAngularSkeletonGraph S) (D : ActualOriginalRoundAngularCell W)
    (fr : frontier W⊆S) {p : X} (pV : p∈G.vertex) (pK : p∈frontier W) :
    ∃ L R : Set X,L∈G.edge ∧ R∈G.edge ∧ L≠R ∧
      ∀ O∈G.edge,(closure O⊆frontier W ∧ p∈closure O)↔O=L ∨ O=R := by
  classical
  let K := frontier W
  let v : K := ⟨p,pK⟩
  let Own := {O∈G.edge | closure O⊆K ∧ p∈closure O}
  let Out := {O∈G.edge | p∉closure O}
  let Foreign : Set X := (G.vertex \ {p})∪⋃O∈Out,closure O
  have outF : Out.Finite := G.finiteEdge.subset (fun _ h=>h.1)
  have fc : IsClosed Foreign :=
    (G.finiteVertex.subset sdiff_subset).isClosed.union (outF.isClosed_biUnion (fun _ _=>isClosed_closure))
  have free : p∉Foreign := by
    rintro (wrong|edges)
    · exact wrong.2 (mem_singleton p)
    · obtain ⟨E,b⟩ := mem_iUnion.mp edges
      obtain ⟨hE,c⟩ := mem_iUnion.mp b
      exact hE.2 c
  obtain ⟨e,ve,E⟩ := D.the_same_original_circle_frontier_has_a_real_open_local_chart_at_every_actual_boundary_point v
  let m := e v
  let g (t : ℝ) := (e.symm t).val
  have gt (t : ℝ) : t∈e.target := by rw [E]; trivial
  have gc : Continuous g := continuous_subtype_val.comp (continuousOn_univ.mp (E ▸ e.continuousOn_symm))
  have gm : g m=p := congrArg Subtype.val (e.left_inv ve)
  have gi : Injective g := fun a b h=>e.symm.injOn (gt a) (gt b) (Subtype.ext h)
  have gK (t : ℝ) : g t∈K := (e.symm t).property
  let Lroom := e.target∩e.symm ⁻¹' (Subtype.val ⁻¹' Foreignᶜ)
  have lo : IsOpen Lroom := e.symm.continuousOn.isOpen_inter_preimage e.open_target
    (fc.isOpen_compl.preimage continuous_subtype_val)
  have ml : m∈Lroom := ⟨gt m,fun bad=>free (gm ▸ bad)⟩
  obtain ⟨δ,pos,small⟩ := Metric.isOpen_iff.mp lo m ml
  let Left := Ioo (m-δ) m
  let Right := Ioo m (m+δ)
  let Window := Ioo (m-δ) (m+δ)
  have winB : Window⊆ball m δ := by
    intro t ht
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have leftW : Left⊆Window := fun _ h=>⟨h.1,h.2.trans (by linarith : m<m+δ)⟩
  have rightW : Right⊆Window := fun _ h=>⟨(by linarith : m-δ<m).trans h.1,h.2⟩
  have read (t : ℝ) (tw : t∈Window) (notm : t≠m) : ∃ O∈Own,g t∈O := by
    have keep : g t∉Foreign := (small (winB tw)).2
    have parts : g t∈G.vertex∪⋃O∈G.edge,O := G.skeleton_exact.le (fr (gK t))
    have elsewhere : g t∉G.vertex := fun h=>keep (Or.inl ⟨h,fun ht=>notm (gi ((mem_singleton_iff.mp ht).trans gm.symm))⟩)
    obtain ⟨O,own⟩ := mem_iUnion.mp (parts.resolve_left elsewhere)
    obtain ⟨o,point⟩ := mem_iUnion.mp own
    have pO : p∈closure O := by
      by_contra no
      exact keep (Or.inr (mem_iUnion.mpr ⟨O,mem_iUnion.mpr ⟨⟨o,no⟩,subset_closure point⟩⟩))
    have all : closure O⊆K := closure_minimal
      (G.an_edge_touching_the_actual_closed_boundary_with_a_true_injective_arc_at_each_hit_is_wholly_on_that_boundary
        o K isClosed_frontier fr
        (fun _ h=>D.each_true_boundary_point_of_that_same_angular_cell_has_its_own_injective_physical_boundary_arc h)
        point (gK t)) isClosed_frontier
    exact ⟨O,⟨o,all,pO⟩,point⟩
  have inSide (a b : ℝ) (ab : a<b) (win : Ioo a b⊆Window) (moff : m∉Ioo a b) :
      ∃ O∈Own,g '' Ioo a b⊆O := by
    let gS (t : ℝ) : S := ⟨g t,fr (gK t)⟩
    have gs : Continuous gS := gc.subtype_mk _
    let T := gS '' Ioo a b
    have tpre : IsPreconnected T := isPreconnected_Ioo.image gS gs.continuousOn
    let give (O : Set X) : Set S := Subtype.val ⁻¹' O
    have openWire (O : Set X) (own : O∈G.edge) : IsOpen (give O) := by
      obtain ⟨J,jo,eq⟩ := G.each_open_edge_is_intrinsically_open_in_the_same_native_skeleton own
      rw [←eq]
      have once : give (S∩J)=give J := by
        ext x
        exact ⟨fun h=>h.2,fun h=>⟨x.property,h⟩⟩
      rw [once]
      exact jo.preimage continuous_subtype_val
    let t0 := (a+b)/2
    have first : t0∈Ioo a b := ⟨by dsimp [t0]; linarith,by dsimp [t0]; linarith⟩
    obtain ⟨O,hO,xO⟩ := read t0 (win first) (fun h=>moff (h ▸ first))
    let B := ⋃ U∈Own \ {O},give U
    have bo : IsOpen B := isOpen_iUnion (fun U=>isOpen_iUnion (fun h=>openWire U h.1.1))
    have dis : Disjoint (give O) B := by
      apply Set.disjoint_left.mpr
      intro x xo r
      obtain ⟨Y,hY⟩ := mem_iUnion.mp r
      obtain ⟨hy,xy⟩ := mem_iUnion.mp hY
      exact Set.disjoint_left.mp (G.differentEdges hO.1 hy.1.1 (fun eq=>hy.2 (eq ▸ mem_singleton O))) xo xy
    have cover : T⊆give O∪B := by
      rintro x ⟨t,ht,rfl⟩
      obtain ⟨U,hU,pt⟩ := read t (win ht) (fun h=>moff (h ▸ ht))
      by_cases eq : U=O
      · exact Or.inl (eq ▸ pt)
      · exact Or.inr (mem_iUnion.mpr ⟨U,mem_iUnion.mpr ⟨⟨hU,eq⟩,pt⟩⟩)
    have same := tpre.subset_left_of_subset_union (openWire O hO.1) bo dis cover ⟨gS t0,⟨t0,first,rfl⟩,xO⟩
    exact ⟨O,hO,by rintro _ ⟨t,ht,rfl⟩; exact same ⟨t,ht,rfl⟩⟩
  have lm : m-δ<m := by linarith
  have rm : m<m+δ := by linarith
  obtain ⟨A,ownA,fromL⟩ := inSide (m-δ) m lm leftW (fun h=>lt_irrefl _ h.2)
  obtain ⟨B,ownB,fromR⟩ := inSide m (m+δ) rm rightW (fun h=>lt_irrefl _ h.1)
  have appClose (Z : Set ℝ) (hz : m∈closure Z) : p∈closure (g '' Z) := by
    have incl : Z⊆g ⁻¹' closure (g '' Z) := fun t ht=>subset_closure ⟨t,ht,rfl⟩
    exact gm ▸ (closure_minimal incl (isClosed_closure.preimage gc) hz)
  have lp : p∈closure (g '' Left) := appClose Left ((closure_Ioo lm.ne).symm ▸ ⟨lm.le,le_rfl⟩)
  have rp : p∈closure (g '' Right) := appClose Right ((closure_Ioo rm.ne).symm ▸ ⟨le_rfl,rm.le⟩)
  let U := e.source∩e ⁻¹' Window
  have uo : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_Ioo
  obtain ⟨N,no,Nread⟩ := isOpen_induced_iff.mp uo
  have vn : p∈N := (show v∈Subtype.val ⁻¹' N from Nread.symm ▸ (show v∈U from ⟨ve,lm,rm⟩))
  have interpret (x : K) (nx : x.val∈N) : x∈e.source ∧ e x∈Window :=
    (show x∈U from Nread ▸ (show x∈Subtype.val ⁻¹' N from nx))
  have different : A≠B := by
    intro eq
    have rb : g '' Right⊆A := eq.symm ▸ fromR
    obtain ⟨F,_,_⟩ := G.realInterval A ownA.1
    obtain ⟨J,jo,jp,fit,pre⟩ :=
      F.near_each_closure_point_one_actual_open_room_leaves_the_same_edge_interior_preconnected ownA.2.2 no vn
    let Z := A∩J
    letI : PreconnectedSpace Z := isPreconnected_iff_preconnectedSpace.mp pre
    let l (x : Z) : K := ⟨x.val,ownA.2.1 (subset_closure x.property.1)⟩
    have lc : Continuous l := continuous_subtype_val.subtype_mk _
    let f (x : Z) := e (l x)
    have fs (x : Z) : l x∈e.source := (interpret (l x) (fit x.property.2)).1
    have lf : Continuous f := continuousOn_univ.mp (e.continuousOn.comp lc.continuousOn (fun x _=>fs x))
    have off (x : Z) : f x≠m := by
      intro hit
      have yy := e.injOn (fs x) ve hit
      exact Set.disjoint_left.mp (G.verticesOffInteriors A ownA.1) x.property.1
        ((congrArg Subtype.val yy).symm ▸ pV)
    have covers : range f⊆Iio m∪Ioi m := by
      rintro _ ⟨x,rfl⟩
      exact (lt_or_gt_of_ne (off x)).elim Or.inl Or.inr
    have sep : Disjoint (Iio m) (Ioi m) := Set.disjoint_left.mpr (fun z a b=>lt_asymm (show z<m from a) (show m<z from b))
    obtain ⟨l0,lj,ll⟩ := (_root_.mem_closure_iff.mp lp) J jo jp
    obtain ⟨r0,rj,rr⟩ := (_root_.mem_closure_iff.mp rp) J jo jp
    let zL : Z := ⟨l0,fromL ll,lj⟩
    let zR : Z := ⟨r0,rb rr,rj⟩
    have readSide (x : Z) (t : ℝ) (h : g t=x.val) : f x=t := by
      have rel : l x=e.symm t := Subtype.ext h.symm
      change e (l x)=t
      rw [rel,e.right_inv (gt t)]
    obtain ⟨t,tl,readl⟩ := ll
    obtain ⟨u,ur,readr⟩ := rr
    have sl : f zL<m := by rw [readSide zL t readl]; exact tl.2
    have sr : m<f zR := by rw [readSide zR u readr]; exact ur.1
    have onlyLeft := (isPreconnected_range lf).subset_left_of_subset_union isOpen_Iio isOpen_Ioi sep covers
      ⟨f zL,mem_range_self _,sl⟩
    exact lt_asymm (onlyLeft (mem_range_self zR)) sr
  refine ⟨A,B,ownA.1,ownB.1,different,?_⟩
  intro O oe
  constructor
  · intro h
    obtain ⟨x,xn,xo⟩ := (_root_.mem_closure_iff.mp h.2) N no vn
    let y : K := ⟨x,h.1 (subset_closure xo)⟩
    have yu := interpret y xn
    let t := e y
    have back : g t=x := congrArg Subtype.val (e.left_inv yu.1)
    have tm : t≠m := by
      intro same
      have equal : x=p := back.symm.trans (same ▸ gm)
      exact Set.disjoint_left.mp (G.verticesOffInteriors O oe) xo (equal.symm ▸ pV)
    rcases lt_or_gt_of_ne tm with low|high
    · have oc : x∈A := fromL ⟨t,⟨yu.2.1,low⟩,back⟩
      exact Or.inl (by by_contra diff; exact Set.disjoint_left.mp (G.differentEdges oe ownA.1 diff) xo oc)
    · have oc : x∈B := fromR ⟨t,⟨high,yu.2.2⟩,back⟩
      exact Or.inr (by by_contra diff; exact Set.disjoint_left.mp (G.differentEdges oe ownB.1 diff) xo oc)
  · rintro (rfl|rfl)
    · exact ownA.2
    · exact ownB.2

#print axioms ActualNativePhysicalAngularSkeletonGraph.every_vertex_on_the_same_actual_round_cell_frontier_has_exactly_two_distinct_incident_native_boundary_edges
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
