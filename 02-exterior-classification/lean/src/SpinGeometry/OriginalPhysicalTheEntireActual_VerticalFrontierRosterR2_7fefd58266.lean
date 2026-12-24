import C30RSeatSpin.OriginalPhysicalEveryNativeFaceContourArcIsItsFiniteFamilyOfExactCompactVerticalGraphsR4

/-! Turn the finite genuine boundary of one actual angular face into a
whole planar roster. We keep the same physical chart followed by its one
previously chosen linear shear. Its compact closure and its frontier are
the exact images of the original closure and frontier; no artificial
chart boundary or independently chosen face is introduced. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => OriginalNativeAnglePlane

def originalActualAngularFaceShear (s : ℝ) : E ≃ₜ E where
  toFun z := (z.1-s*z.2,z.2)
  invFun z := (z.1+s*z.2,z.2)
  left_inv z := Prod.ext (sub_add_cancel _ _) rfl
  right_inv z := Prod.ext (add_sub_cancel_right _ _) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

structure ActualClosedProjectedPhysicalContourArc where
  lo : ℝ
  hi : ℝ
  span : lo<hi
  height : C(Icc lo hi,ℝ)

def ActualClosedProjectedPhysicalContourArc.image
    (R : ActualClosedProjectedPhysicalContourArc) : Set E :=
  range (fun (t : Icc R.lo R.hi)=>(t.val,R.height t))

structure ActualProjectedAngularFaceRoster {X : Type*} [TopologicalSpace X] (F : Set X) where
  read : OpenPartialHomeomorph X E
  sameRoom : closure F⊆read.source
  openImage : IsOpen (read '' F)
  closure_exact : closure (read '' F)=read '' closure F
  frontier_exact : frontier (read '' F)=read '' frontier F
  compactClosure : IsCompact (closure (read '' F))
  vertex : Set E
  finiteVertex : vertex.Finite
  graphs : Set ActualClosedProjectedPhysicalContourArc
  finiteGraphs : graphs.Finite
  genuine : frontier (read '' F)=vertex∪⋃r∈graphs,r.image

private theorem true_face_chart_transports_its_own_frontier_and_compact_closure
    {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X E) (F : Set X)
    (Fo : IsOpen F) (cF : IsCompact (closure F)) (room : closure F⊆e.source) :
    IsOpen (e '' F) ∧ closure (e '' F)=e '' closure F ∧
      frontier (e '' F)=e '' frontier F ∧ IsCompact (closure (e '' F)) := by
  have Froom : F⊆e.source := subset_closure.trans room
  have Ieq : e '' F=e.target∩e.symm ⁻¹' F := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨e.map_source (Froom hx),by
        change e.symm (e x)∈F
        rwa [e.left_inv (Froom hx)]⟩
    · intro hz
      exact ⟨e.symm z,hz.2,e.right_inv hz.1⟩
  have Io : IsOpen (e '' F) := Ieq.symm ▸ e.continuousOn_symm.isOpen_inter_preimage e.open_target Fo
  have cc : IsCompact (e '' closure F) := cF.image_of_continuousOn (e.continuousOn.mono room)
  have C : closure (e '' F)=e '' closure F := by
    apply le_antisymm (closure_minimal (image_mono subset_closure) cc.isClosed)
    rintro _ ⟨x,hx,rfl⟩
    apply _root_.mem_closure_iff.mpr
    intro O Oo near
    have V := e.continuousOn.isOpen_inter_preimage e.open_source Oo
    obtain ⟨y,hy,hyF⟩ := (_root_.mem_closure_iff.mp hx) (e.source∩e ⁻¹' O) V ⟨room hx,near⟩
    exact ⟨e y,hy.2,⟨y,hyF,rfl⟩⟩
  refine ⟨Io,C,?_,C.symm ▸ cc⟩
  rw [frontier,Io.interior_eq,C,frontier,Fo.interior_eq]
  ext z
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,notI⟩
    exact ⟨y,⟨hy,fun h=>notI ⟨y,h,rfl⟩⟩,rfl⟩
  · rintro ⟨x,⟨hx,xF⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro ⟨y,yF,same⟩
    exact xF ((e.injOn (Froom yF) (room hx) same) ▸ yF)

theorem ActualOriginalAngularFaceBoundaryPrice.the_whole_actual_charted_face_has_its_own_finite_vertical_frontier_roster
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    {P : Finset X} {D : X→ActualOriginalNativeAngularDiscSeed X} {r : X→ℝ} {F : Set X}
    (B : ActualOriginalAngularFaceBoundaryPrice P D r F) (Fo : IsOpen F)
    (native : ∀i,(D i).chart=chartAt E (D i).center)
    (bounds : ∀i : ↥P,0<r i.val ∧ r i.val≤(D i.val).limit) :
    ∃ R : ActualProjectedAngularFaceRoster F,
      ∀x,R.read x=originalActualAngularFaceShear B.proj ((D B.chartOwner.val).chart x) := by
  classical
  let E₀ := (D B.chartOwner.val).chart
  let e := E₀.trans (originalActualAngularFaceShear B.proj).toOpenPartialHomeomorph
  have room : closure F⊆e.source := fun x hx=>⟨B.chartOfClosure hx,mem_univ _⟩
  obtain ⟨op,closureEq,frontierEq,cF⟩ :=
    true_face_chart_transports_its_own_frontier_and_compact_closure e F Fo B.compactClosure room
  let I := Σi : ↥P,↥(B.edge i)
  letI : ∀i : ↥P,Fintype (B.edge i) := fun i=>(B.finiteEdge i).fintype
  let physical (i : I) := (D i.1.val).realCircle (r i.1.val)
  let γ (i : I) := E₀ ∘ physical i
  have full (i : I) := B.the_original_face_arc_is_covered_by_its_finite_actual_vertical_graphs
    native bounds i.1 i.2.val i.2.property
  choose C finiteC covered register using full
  let J := Σi : I,↥(C i)
  letI : ∀i : I,Fintype (C i) := fun i=>(finiteC i).fintype
  let V (j : J) := Classical.choice (register j.1 j.2.val j.2.property)
  let l (j : J) := (j.2.val : ℝ×ℝ).1
  let h (j : J) := (j.2.val : ℝ×ℝ).2
  let p (j : J) (t : ℝ) := (γ j.1 t).1-B.proj*(γ j.1 t).2
  have diff (j : J) : p j (l j)≠p j (h j) := by
    intro eq
    have w := (V j).strictInterval
    let a : Icc (l j) (h j) := ⟨l j,le_rfl,w.le⟩
    let b : Icc (l j) (h j) := ⟨h j,w.le,le_rfl⟩
    have same : (V j).mark a=(V j).mark b :=
      Subtype.ext ((V j).horizontal_exact a |>.trans (eq.trans ((V j).horizontal_exact b).symm))
    exact w.ne (congrArg Subtype.val ((V j).mark.injective same))
  have inOrder (j : J) : min (p j (l j)) (p j (h j))<max (p j (l j)) (p j (h j)) := by
    rcases lt_or_gt_of_ne (diff j) with a|b
    · rwa [min_eq_left a.le,max_eq_right a.le]
    · rwa [min_eq_right b.le,max_eq_left b.le]
  let G (j : J) : ActualClosedProjectedPhysicalContourArc :=
    ⟨min (p j (l j)) (p j (h j)),max (p j (l j)) (p j (h j)),inOrder j,(V j).height⟩
  have image (j : J) : e '' (physical j.1 '' Icc (l j) (h j))=(G j).image := by
    have ar := (V j).image_exact
    rw [image_image] at ar ⊢
    exact ar
  let vertices := e '' B.vertex
  let graphs := range G
  refine ⟨⟨e,room,op,closureEq,frontierEq,cF,vertices,B.finiteVertex.image e,graphs,Set.finite_range G,?_⟩,fun _=>rfl⟩
  rw [frontierEq]
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [B.nativeBoundary] at hx
    rcases hx with v|r
    · exact Or.inl ⟨x,v,rfl⟩
    · obtain ⟨i,ri⟩ := mem_iUnion.mp r
      obtain ⟨p0,rp⟩ := mem_iUnion.mp ri
      obtain ⟨hp,t,ht,rfl⟩ := mem_iUnion.mp rp
      let j : I := ⟨i,⟨p0,hp⟩⟩
      have belong : t∈⋃ q∈C j,Icc q.1 q.2 := (covered j) ▸ ht
      obtain ⟨p1,rr⟩ := mem_iUnion.mp belong
      obtain ⟨hp1,ht1⟩ := mem_iUnion.mp rr
      let k : J := ⟨j,⟨p1,hp1⟩⟩
      exact Or.inr (mem_iUnion.mpr ⟨G k,mem_iUnion.mpr
        ⟨⟨k,rfl⟩,(image k) ▸ ⟨physical k.1 t,⟨t,ht1,rfl⟩,rfl⟩⟩⟩)
  · rintro (⟨x,hx,rfl⟩|hrs)
    · exact ⟨x,B.nativeBoundary.symm ▸ Or.inl hx,rfl⟩
    · obtain ⟨c,hc⟩ := mem_iUnion.mp hrs
      obtain ⟨⟨j,rfl⟩,inside⟩ := mem_iUnion.mp hc
      obtain ⟨x,⟨t,ht,rfl⟩,rfl⟩ := (image j).symm ▸ inside
      have belongs : t∈Icc j.1.2.val.1 j.1.2.val.2 :=
        (covered j.1).symm ▸ mem_iUnion.mpr ⟨j.2.val,mem_iUnion.mpr ⟨j.2.property,ht⟩⟩
      exact ⟨physical j.1 t,B.nativeBoundary.symm ▸ Or.inr (mem_iUnion.mpr ⟨j.1.1,mem_iUnion.mpr
        ⟨j.1.2.val,mem_iUnion.mpr ⟨j.1.2.property,t,belongs,rfl⟩⟩⟩),rfl⟩

#print axioms ActualOriginalAngularFaceBoundaryPrice.the_whole_actual_charted_face_has_its_own_finite_vertical_frontier_roster
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

