import C30RSeatSpin.OriginalPhysicalTheWholeActualAngularFacePolygonsAndCutEdgesPullBackToTheirOwnPhysicalCarrierR3

/-! The finite geometry of each actual original face now assembles on the
whole original compact angular carrier. The old contours stay literally
unchanged. Added cut edges lie in their own old face and their two ends
are on its true old frontier. The complement of the compact skeleton is
the disjoint family of genuine open polygon cells. No sphere is assumed.
-/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => OriginalNativeAnglePlane

structure ActualOriginalAngularOneFaceBlock {X : Type*} [TopologicalSpace X] (F : Set X) where
  atlas : ActualProjectedAngularFaceRoster F
  marks : Set ℝ
  data : ActualWholeProjectedAngularFaceCells (atlas.read '' F) marks

structure ActualOriginalAngularPolygonAndEdgeCensus {X : Type*} [TopologicalSpace X] (Contour : Set X) where
  polygons : Set (Set X)
  cuts : Set (Set X)
  finitePolygons : polygons.Finite
  finiteCuts : cuts.Finite
  differentPolygons : polygons.PairwiseDisjoint id
  differentCuts : cuts.PairwiseDisjoint id
  cover : (univ : Set X)=Contour∪(⋃W∈polygons,W)∪(⋃W∈cuts,W)
  polygonPrice : ∀ W∈polygons,IsOpen W ∧ W.Nonempty ∧ IsPreconnected W ∧ W⊆Contourᶜ ∧
    ∃ a b : ℝ,a<b ∧ ∃ L R : Bool,
      let K := originalActualConvexVerticalPolygon a b L R
      IsCompact K ∧ Convex ℝ K ∧ Nonempty (K ≃ₜ closure W)
  cutPrice : ∀W∈cuts,W.Nonempty ∧ W⊆Contourᶜ ∧ closure W \ W⊆Contour ∧
    ∃ a b : ℝ,a<b ∧ ∃ f : Icc a b ≃ₜ closure W,
      (fun t : Icc a b=>(f t).val) '' (Subtype.val ⁻¹' Ioo a b)=W
  piecesAvoidCuts : ∀ U∈polygons,∀W∈cuts,Disjoint U W
  compactSkeleton : IsCompact (Contour∪⋃W∈cuts,closure W)
  skeleton_exact : (Contour∪⋃W∈cuts,closure W)ᶜ=⋃W∈polygons,W

theorem the_same_actual_original_angular_carrier_is_covered_by_its_finite_true_polygon_interiors_and_cut_edges
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    {P : Finset X} {D : X→ActualOriginalNativeAngularDiscSeed X} {r : X→ℝ}
    (H : ActualOriginalAngularNativeCircleArrangement P D r)
    (native : ∀i,(D i).chart=chartAt E (D i).center)
    (cover : ∀x,∃i∈P,x∈(D i).actualOpenDisc (r i)) :
    Nonempty (ActualOriginalAngularPolygonAndEdgeCensus
      (⋃ i : ↥P,(D i.val).actualContour (r i.val))) := by
  classical
  let C := ⋃i : ↥P,(D i.val).actualContour (r i.val)
  let U := originalActualAngularContourComplement P D r
  let Faces := {F : Set X | ∃x∈U,F=connectedComponentIn U x}
  obtain ⟨Ff,Fdata⟩ :=
    the_whole_actual_native_angular_contour_arrangement_has_its_own_finite_family_of_planar_complementary_faces H native cover
  letI : Fintype Faces := Ff.fintype
  have bounds (i : ↥P) : 0<r i.val ∧ r i.val≤(D i.val).limit :=
    ⟨(D i.val).inner_pos.trans (H.1 i.val i.property).1,(H.1 i.val i.property).2.le⟩
  have Uo : IsOpen U := (isClosed_iUnion_of_finite (fun i : ↥P=>
    ((D i.val).true_real_circle_is_continuous_and_its_actual_set_is_compact
      (bounds i).1.le (bounds i).2).2.isClosed)).isOpen_compl
  letI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  letI : LocallyConnectedSpace X := inferInstance
  have included (i : Faces) : i.val⊆U := by
    obtain ⟨q,hq,Fq⟩ := i.property
    rw [Fq]
    exact connectedComponentIn_subset U q
  have sameFace {i j : Faces} {x : X} (hi : x∈i.val) (hj : x∈j.val) : i=j := by
    obtain ⟨a,_,ha⟩ := i.property
    obtain ⟨b,_,hb⟩ := j.property
    rw [ha] at hi
    rw [hb] at hj
    exact Subtype.ext (ha.trans ((connectedComponentIn_eq hi).trans (connectedComponentIn_eq hj).symm) |>.trans hb.symm)
  have front (i : Faces) : frontier i.val⊆C := by
    intro z hz
    by_contra no
    have u : z∈U := no
    obtain ⟨x,hx,eq⟩ := i.property
    let W := connectedComponentIn U z
    have Wopen : IsOpen W := Uo.connectedComponentIn
    have memW : z∈W := mem_connectedComponentIn u
    have iOpen : IsOpen i.val := (Fdata x hx).1 |> fun h=>eq.symm ▸ h
    obtain ⟨p,hp,qp⟩ := (_root_.mem_closure_iff.mp hz.1) W Wopen memW
    have same : W=i.val := (connectedComponentIn_eq hp).trans
      ((connectedComponentIn_eq (show p∈connectedComponentIn U x from eq ▸ qp)).symm.trans eq.symm)
    have realMem : z∈i.val := same ▸ memW
    exact hz.2 (iOpen.interior_eq.symm ▸ realMem)
  have each (i : Faces) : Nonempty (ActualOriginalAngularOneFaceBlock i.val) := by
    obtain ⟨x,hx,eq⟩ := i.property
    rw [eq]
    obtain ⟨B⟩ := every_actual_native_complementary_face_has_its_exact_finite_original_arc_boundary_in_one_actual_projection
      H native cover x hx
    obtain ⟨R,_⟩ := B.the_whole_actual_charted_face_has_its_own_finite_vertical_frontier_roster
      (Fdata x hx).1 native bounds
    obtain ⟨Q⟩ := R.one_full_original_face_has_its_complete_finite_open_polygon_and_cut_edge_rosters H x
    exact ⟨⟨R,_,Q⟩⟩
  let B (i : Faces) := Classical.choice (each i)
  let A (i : Faces) := (B i).atlas
  let M (i : Faces) := (B i).marks
  let Bc (i : Faces) := (B i).data
  letI : ∀i : Faces,Fintype (M i) := fun i=>(Bc i).finiteMarks.fintype
  let faceCell (i : Faces) (W : Set E) := (A i).read.symm '' W
  let cellSet (i : Faces) := faceCell i '' (Bc i).cells
  let Cells := ⋃i:Faces,cellSet i
  let line (x : ℝ) (y : ℝ) : E := (x,y)
  let cut (i : Faces) (x : M i) (p : ℝ×ℝ) := faceCell i (line x.val '' Ioo p.1 p.2)
  let cutLine (i : Faces) (x : M i) := cut i x '' (Bc i).edges x.val
  let Cuts := ⋃i:Faces,⋃x : M i,cutLine i x
  have Cf : Cells.Finite := Set.finite_iUnion (fun i=>(Bc i).finiteCells.image (faceCell i))
  have Df : Cuts.Finite := Set.finite_iUnion (fun i=>Set.finite_iUnion
    (fun x=>((Bc i).finiteEdge x.val x.property).image (cut i x)))
  have cap (i : Faces) (W : Set E) (hW : W∈(Bc i).cells) :
      ActualMarkedSlabBandPrice ((A i).read '' i.val) W := Classical.choice ((Bc i).realCell W hW)
  have cellRoom (i : Faces) (W : Set E) (hW : W∈(Bc i).cells) : faceCell i W⊆i.val :=
    ((A i).each_whole_actual_planar_cell_pulls_back_to_the_same_original_physical_face (cap i W hW)).2.2.2.1
  have cellChart (i : Faces) (W : Set E) (hW : W∈(Bc i).cells) : W⊆(A i).read.target := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := (cap i W hW).insideOriginalFace hw
    exact (A i).read.map_source ((A i).sameRoom (subset_closure hx))
  have planeCut (i : Faces) (x : M i) (p : ℝ×ℝ) (hp : p∈(Bc i).edges x.val) :
      line x.val '' Ioo p.1 p.2⊆(A i).read '' i.val := by
    rintro _ ⟨y,hy,rfl⟩
    have h : y∈⋃q∈(Bc i).edges x.val,Ioo q.1 q.2 :=
      mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hp,hy⟩⟩
    have inside : y∈(fun t : ℝ=>(x.val,t)) ⁻¹' ((A i).read '' i.val) := by
      rw [(Bc i).exactLine x.val x.property]
      exact h
    exact inside
  have cutTarget (i : Faces) (x : M i) (p : ℝ×ℝ) (hp : p∈(Bc i).edges x.val)
      {y : ℝ} (hy : y∈Ioo p.1 p.2) : line x.val y∈(A i).read.target := by
    obtain ⟨u,hU,eq⟩ := planeCut i x p hp ⟨y,hy,rfl⟩
    exact eq ▸ (A i).read.map_source ((A i).sameRoom (subset_closure hU))
  have cutResult (i : Faces) (x : M i) (p : ℝ×ℝ) (hp : p∈(Bc i).edges x.val) :
      (cut i x p).Nonempty ∧ cut i x p⊆i.val ∧ closure (cut i x p) \ cut i x p⊆frontier i.val ∧
        ∃ e : Icc p.1 p.2 ≃ₜ closure (cut i x p),∀t,(e t).val=(A i).read.symm (x.val,t.val) := by
    obtain ⟨ab,hl,hr,cl,e,read⟩ := (Bc i).trueEdge x.val x.property p hp
    exact (A i).the_true_vertical_edge_pulls_back_with_both_endpoints_on_the_original_frontier
      x.val p.1 p.2 ab (planeCut i x p hp) hl hr cl e read
  have reg (i : Faces) (W : Set E) (hW : W∈(Bc i).cells) :
      W⊆Prod.fst ⁻¹' (M i)ᶜ := by
    intro z hz
    have hz' : z∈⋃V∈(Bc i).cells,V := mem_iUnion.mpr ⟨W,mem_iUnion.mpr ⟨hW,hz⟩⟩
    exact (((Bc i).exactOpenCells).symm ▸ hz').2
  have separate : ∀ A₁∈Cells,∀A₂∈Cuts,Disjoint A₁ A₂ := by
    intro A₁ h₁ A₂ h₂
    obtain ⟨i,W,hW,rfl⟩ := mem_iUnion.mp h₁
    obtain ⟨j,hj⟩ := mem_iUnion.mp h₂
    obtain ⟨x,p,hp,rfl⟩ := mem_iUnion.mp hj
    apply Set.disjoint_left.mpr
    intro z hz he
    have q1 := cellRoom i W hW hz
    have q2 := (cutResult j x p hp).2.1 he
    have same : i=j := sameFace q1 q2
    subst j
    obtain ⟨w,hw,eqW⟩ := hz
    obtain ⟨_,⟨y,hy,rfl⟩,eqY⟩ := he
    have targetY := cutTarget i x p hp hy
    have eq := (A i).read.symm.injOn (cellChart i W hW hw) targetY (eqW.trans eqY.symm)
    exact (reg i W hW hw) ((congrArg Prod.fst eq).symm ▸ x.property)
  have different : Cells.PairwiseDisjoint id := by
    intro O ho W hw ne
    obtain ⟨i,p,ip,rfl⟩ := mem_iUnion.mp ho
    obtain ⟨j,q,jq,rfl⟩ := mem_iUnion.mp hw
    apply Set.disjoint_left.mpr
    intro z hp hq
    have same : i=j := sameFace (cellRoom i p ip hp) (cellRoom j q jq hq)
    subst j
    obtain ⟨x,hx,ex⟩ := hp
    obtain ⟨y,hy,ey⟩ := hq
    have eq := (A i).read.symm.injOn (cellChart i p ip hx) (cellChart i q jq hy) (ex.trans ey.symm)
    have shapes : p=q := by
      by_contra n
      exact Set.disjoint_left.mp ((Bc i).disjointCells ip jq n) hx (eq.symm ▸ hy)
    exact ne (congrArg (faceCell i) shapes)
  have cutDisjoint : Cuts.PairwiseDisjoint id := by
    intro G hg T ht ne
    obtain ⟨i,hi⟩ := mem_iUnion.mp hg
    obtain ⟨j,hj⟩ := mem_iUnion.mp ht
    obtain ⟨x,p,hp,rfl⟩ := mem_iUnion.mp hi
    obtain ⟨y,q,hq,rfl⟩ := mem_iUnion.mp hj
    apply Set.disjoint_left.mpr
    intro z hpz hqz
    have ej : i=j := sameFace ((cutResult i x p hp).2.1 hpz) ((cutResult j y q hq).2.1 hqz)
    subst j
    obtain ⟨_,⟨u,hu,rfl⟩,eu⟩ := hpz
    obtain ⟨_,⟨v,hv,rfl⟩,ev⟩ := hqz
    have physical : line x.val u=line y.val v :=
      (A i).read.symm.injOn (cutTarget i x p hp hu) (cutTarget i y q hq hv) (eu.trans ev.symm)
    have marks : x=y := Subtype.ext (congrArg Prod.fst physical)
    subst y
    have param : u=v := congrArg Prod.snd physical
    have diff : p≠q := fun eq=>ne (congrArg (cut i x) eq)
    exact Set.disjoint_left.mp ((Bc i).disjointEdge x.val x.property hp hq diff) hu (param.symm ▸ hv)
  have coverAll : (univ : Set X)=C∪(⋃W∈Cells,W)∪(⋃W∈Cuts,W) := by
    ext z
    constructor
    · intro _
      by_cases old : z∈C
      · exact Or.inl (Or.inl old)
      · have zU : z∈U := old
        let i : Faces := ⟨connectedComponentIn U z,z,zU,rfl⟩
        have inFace : z∈i.val := mem_connectedComponentIn zU
        let y := (A i).read z
        have enter : y∈(A i).read '' i.val := ⟨z,inFace,rfl⟩
        have back : (A i).read.symm y=z := (A i).read.left_inv ((A i).sameRoom (subset_closure inFace))
        by_cases hm : y.1∈M i
        · let x : M i := ⟨y.1,hm⟩
          have loc : y.2∈(line x.val) ⁻¹' ((A i).read '' i.val) := enter
          have ll := (Bc i).exactLine x.val hm
          rw [ll] at loc
          obtain ⟨p,hp⟩ := mem_iUnion.mp loc
          obtain ⟨mark,ym⟩ := mem_iUnion.mp hp
          have zIn : z∈cut i x p := ⟨y,⟨y.2,ym,rfl⟩,back⟩
          exact Or.inr (mem_iUnion.mpr ⟨cut i x p,mem_iUnion.mpr
            ⟨mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨x,p,mark,rfl⟩⟩,zIn⟩⟩)
        · have yIn : y∈⋃ W∈(Bc i).cells,W := (Bc i).exactOpenCells ▸ ⟨enter,hm⟩
          obtain ⟨W,hW⟩ := mem_iUnion.mp yIn
          obtain ⟨e,r⟩ := mem_iUnion.mp hW
          have zIn : z∈faceCell i W := ⟨y,r,back⟩
          exact Or.inl (Or.inr (mem_iUnion.mpr ⟨faceCell i W,mem_iUnion.mpr
            ⟨mem_iUnion.mpr ⟨i,W,e,rfl⟩,zIn⟩⟩))
    · intro _
      exact mem_univ _
  have price (W : Set X) (hW : W∈Cells) :
      IsOpen W ∧ W.Nonempty ∧ IsPreconnected W ∧ W⊆Cᶜ ∧
      ∃ a b : ℝ,a<b ∧ ∃ L R : Bool,
        let K := originalActualConvexVerticalPolygon a b L R
        IsCompact K ∧ Convex ℝ K ∧ Nonempty (K ≃ₜ closure W) := by
    obtain ⟨i,W0,h,rfl⟩ := mem_iUnion.mp hW
    have A0 := cap i W0 h
    obtain ⟨openW,nonemptyW,pre,within,a,b,L,K,Kc,Kconv,⟨e⟩⟩ :=
      (A i).each_whole_actual_planar_cell_pulls_back_to_the_same_original_physical_face A0
    have legit : a<b := by
      let Z := originalActualConvexVerticalPolygon a b L K
      have Wi : closure (faceCell i W0)⊆(A i).read.source :=
        (closure_mono within).trans (A i).sameRoom
      have Wchart : closure W0⊆(A i).read.target := by
        have h0 := closure_mono A0.insideOriginalFace
        rw [(A i).closure_exact] at h0
        intro z hz
        obtain ⟨q,hq,rfl⟩ := h0 hz
        exact (A i).read.map_source ((A i).sameRoom hq)
      have cw : IsCompact (closure W0) := (A i).compactClosure.of_isClosed_subset isClosed_closure
        (closure_mono A0.insideOriginalFace)
      obtain ⟨_,move,_⟩ := the_actual_invertible_angular_chart_pulls_the_whole_compact_piece_and_its_genuine_closure_back_to_the_original_carrier
        (A i).read W0 cw Wchart
      exact the_recorded_convex_polygon_of_a_true_open_native_angular_cell_has_positive_horizontal_width
        W0 A0.openBand A0.inhabitedBand (e.trans move.symm)
    exact ⟨openW,nonemptyW,pre,within.trans (included i),a,b,legit,L,K,Kc,Kconv,⟨e⟩⟩
  have edgePrice (W : Set X) (hW : W∈Cuts) :
      W.Nonempty ∧ W⊆Cᶜ ∧ closure W \ W⊆C ∧
      ∃ a b : ℝ,a<b ∧ ∃ f : Icc a b ≃ₜ closure W,
        (fun t : Icc a b=>(f t).val) '' (Subtype.val ⁻¹' Ioo a b)=W := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hW
    obtain ⟨x,p,hp,rfl⟩ := mem_iUnion.mp hi
    obtain ⟨n,stays,ends,e,read⟩ := cutResult i x p hp
    have ab := ((Bc i).trueEdge x.val x.property p hp).1
    refine ⟨n,stays.trans (included i),ends.trans (front i),p.1,p.2,ab,e,?_⟩
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨line x.val t.val,⟨t.val,ht,rfl⟩,(read t).symm⟩
    · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
      let y : Icc p.1 p.2 := ⟨t,Ioo_subset_Icc_self ht⟩
      exact ⟨y,ht,read y⟩
  let Sk := C∪⋃W∈Cuts,closure W
  have sk : Skᶜ=⋃W∈Cells,W := by
    ext x
    constructor
    · intro outside
      have all : x∈C∪(⋃W∈Cells,W)∪(⋃W∈Cuts,W) := coverAll ▸ mem_univ x
      rcases all with (old|cell)|cut
      · exact (outside (Or.inl old)).elim
      · exact cell
      · obtain ⟨W,hW⟩ := mem_iUnion.mp cut
        obtain ⟨d,hx⟩ := mem_iUnion.mp hW
        exact (outside (Or.inr (mem_iUnion.mpr ⟨W,mem_iUnion.mpr ⟨d,subset_closure hx⟩⟩))).elim
    · intro cell bad
      obtain ⟨W,hW⟩ := mem_iUnion.mp cell
      obtain ⟨c,point⟩ := mem_iUnion.mp hW
      rcases bad with old|closedEdge
      · exact (price W c).2.2.2.1 point old
      · obtain ⟨V,hV⟩ := mem_iUnion.mp closedEdge
        obtain ⟨v,cl⟩ := mem_iUnion.mp hV
        by_cases inEdge : x∈V
        · exact Set.disjoint_left.mp (separate W c V v) point inEdge
        · exact (price W c).2.2.2.1 point ((edgePrice V v).2.2.1 ⟨cl,inEdge⟩)
  have skOpen : IsOpen Skᶜ := by
    rw [sk]
    exact isOpen_iUnion (fun W=>isOpen_iUnion (fun h=>(price W h).1))
  exact ⟨⟨Cells,Cuts,Cf,Df,different,cutDisjoint,coverAll,price,edgePrice,separate,
    (isOpen_compl_iff.mp skOpen).isCompact,sk⟩⟩

#print axioms the_same_actual_original_angular_carrier_is_covered_by_its_finite_true_polygon_interiors_and_cut_edges
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

