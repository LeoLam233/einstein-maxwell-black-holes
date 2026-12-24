import C30RSeatSpin.OriginalPhysicalEveryActualOpenAngularContourEdgeHasItsWholeOriginalFaceIncidenceR2
import C30RSeatSpin.OriginalPhysicalTheTrueAngularContourWithItsOwnFiniteMarksSplitsIntoFinitelyManyGenuineEmbeddedArcsR2
import C30RSeatSpin.OriginalPhysicalTheActualAngularArcsInAnyOneNativeFaceChartHaveAFiniteProjectionCriticalSetR2

/-! Read each actual face boundary as finitely many of the same entire
closed contour arcs plus the original finite marked vertices. The two
endpoints of each participating arc really lie on this same boundary.
All these physical arcs stay in one actual chart of the compact face
closure, so the finite critical directions can be chosen jointly there. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => OriginalNativeAnglePlane
variable {X : Type*} [TopologicalSpace X]

structure ActualOriginalAngularFaceBoundaryPrice
    (P : Finset X) (D : X→ActualOriginalNativeAngularDiscSeed X) (r : X→ℝ) (F : Set X) where
  chartOwner : ↥P
  chartOfClosure : closure F⊆(D chartOwner.val).chart.source
  compactClosure : IsCompact (closure F)
  vertex : Set X
  finiteVertex : vertex.Finite
  edge : ↥P→Set (ℝ×ℝ)
  finiteEdge : ∀i,(edge i).Finite
  nativeBoundary : frontier F=vertex∪⋃ i : ↥P,⋃ p∈edge i,
    (D i.val).realCircle (r i.val) '' Icc p.1 p.2
  edgesEmbedded : ∀i p,p∈edge i→p.1<p.2 ∧
    ∃ j : (Icc p.1 p.2)≃ₜ ((D i.val).realCircle (r i.val) '' Icc p.1 p.2),
      ∀ t,(j t).val=(D i.val).realCircle (r i.val) t.val
  proj : ℝ
  projValid : 0<proj ∧ proj<1
  arcCritical : ∀i p,p∈edge i→
    let γ := (D chartOwner.val).chart ∘ (D i.val).realCircle (r i.val)
    let u := fun t : ℝ=>(γ t).1-proj*(γ t).2
    {t | t∈Icc p.1 p.2 ∧ deriv u t=0}.Finite ∧
      ∀ t∈Icc p.1 p.2,deriv u t=0→deriv (deriv u) t≠0

theorem every_actual_native_complementary_face_has_its_exact_finite_original_arc_boundary_in_one_actual_projection
    [T2Space X] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    {P : Finset X} {D : X→ActualOriginalNativeAngularDiscSeed X} {r : X→ℝ}
    (H : ActualOriginalAngularNativeCircleArrangement P D r)
    (native : ∀i,(D i).chart=chartAt E (D i).center)
    (cover : ∀x,∃i∈P,x∈(D i).actualOpenDisc (r i))
    (x : X) (hx : x∈originalActualAngularContourComplement P D r) :
    Nonempty (ActualOriginalAngularFaceBoundaryPrice P D r
      (connectedComponentIn (originalActualAngularContourComplement P D r) x)) := by
  classical
  let I := ↥P
  let γ (i : I) := (D i.val).realCircle (r i.val)
  let C (i : I) := (D i.val).actualContour (r i.val)
  let U := originalActualAngularContourComplement P D r
  let F := connectedComponentIn U x
  have bds (i : I) : 0<r i.val ∧ r i.val≤(D i.val).limit :=
    ⟨(D i.val).inner_pos.trans (H.1 i.val i.property).1,(H.1 i.val i.property).2.le⟩
  have cc (i : I) : Continuous (γ i) :=
    ((D i.val).true_real_circle_is_continuous_and_its_actual_set_is_compact (bds i).1.le (bds i).2).1
  have Uo : IsOpen U := (isClosed_iUnion_of_finite (fun i : I=>
    ((D i.val).true_real_circle_is_continuous_and_its_actual_set_is_compact (bds i).1.le (bds i).2).2.isClosed)).isOpen_compl
  obtain ⟨Fo,k,hk,_,_,compact,stay⟩ :=
    (the_whole_actual_native_angular_contour_arrangement_has_its_own_finite_family_of_planar_complementary_faces
      H native cover).2 x hx
  letI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  letI : LocallyConnectedSpace X := inferInstance
  have front (q : X) (hq : q∈frontier F) : q∈⋃i:I,C i := by
    by_contra no
    have qU : q∈U := no
    let W := connectedComponentIn U q
    have Wo : IsOpen W := Uo.connectedComponentIn
    have memW : q∈W := mem_connectedComponentIn qU
    obtain ⟨z,zw,zf⟩ := (_root_.mem_closure_iff.mp hq.1) W Wo memW
    have same : W=F := (connectedComponentIn_eq zw).trans (connectedComponentIn_eq zf).symm
    have qq : q∈F := same ▸ memW
    have fop : IsOpen F := Fo
    exact hq.2 (fop.interior_eq.symm ▸ qq)
  let pair (i j : I) := if i=j then (∅ : Set X) else C i ∩ C j
  let W := ⋃i:I,⋃j:I,pair i j
  have wf : W.Finite := by
    apply Set.finite_iUnion
    intro i
    apply Set.finite_iUnion
    intro j
    by_cases h : i=j
    · simp [pair,h]
    · have neq : i.val≠j.val := fun e=>h (Subtype.ext e)
      simpa only [pair,if_neg h,C] using H.2.1 i.val i.property j.val j.property neq
  have crossing {i j : I} (ne : i≠j) {q : X} (qi : q∈C i) (qj : q∈C j) : q∈W :=
    mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,by simpa only [pair,if_neg ne] using (show q∈C i∩C j from ⟨qi,qj⟩)⟩⟩
  have data (i : I) :=
    the_actual_angular_circle_is_covered_by_its_finite_marked_vertices_and_finitely_many_true_embedded_open_edges
      (D i.val) (bds i).1 (bds i).2 W wf
  choose S R Sfin Rfin Ssub describe arcs using data
  let Good (i : I) := {p | p∈R i ∧ γ i '' Ioo p.1 p.2⊆closure F}
  have fg (i : I) : (Good i).Finite := (Rfin i).subset (fun _ h=>h.1)
  let Z := (⋃i:I,γ i '' S i)∩frontier F
  have fz : Z.Finite := (Set.finite_iUnion (fun i=>(Sfin i).image (γ i))).inter_of_left _
  have fullArc (i : I) (p : ℝ×ℝ) (hp : p∈R i) : γ i '' Icc p.1 p.2⊆C i := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨t,⟨(Ssub i (arcs i p hp).1).1.trans ht.1,ht.2.trans (Ssub i (arcs i p hp).2.1).2⟩,rfl⟩
  have noCross (i : I) (p : ℝ×ℝ) (hp : p∈R i) (t : ℝ) (ht : t∈Ioo p.1 p.2)
      (j : I) (ne : j≠i) : γ i t∉C j := by
    intro hj
    have wc := crossing (Ne.symm ne) (fullArc i p hp ⟨t,Ioo_subset_Icc_self ht,rfl⟩) hj
    exact Set.disjoint_left.mp (arcs i p hp).2.2.2.1 ⟨t,ht,rfl⟩ (Or.inl wc)
  have onFront (i : I) (p : ℝ×ℝ) (hp : p∈Good i) : γ i '' Icc p.1 p.2⊆frontier F := by
    rintro _ ⟨t,ht,rfl⟩
    have lower : Ioo p.1 p.2⊆(γ i) ⁻¹' closure F := fun t ht=>hp.2 ⟨t,ht,rfl⟩
    have closed : IsClosed ((γ i) ⁻¹' closure F) := isClosed_closure.preimage (cc i)
    have tcl : t∈closure (Ioo p.1 p.2) := by
      rwa [closure_Ioo (arcs i p hp.1).2.2.1.ne]
    refine ⟨closure_minimal lower closed tcl,?_⟩
    intro f
    have into : γ i t∈U := connectedComponentIn_subset U x (interior_subset f)
    exact into (mem_iUnion.mpr ⟨i,fullArc i p hp.1 ⟨t,ht,rfl⟩⟩)
  have entire : frontier F=Z∪⋃ i : I,⋃ p∈Good i,γ i '' Icc p.1 p.2 := by
    ext q
    constructor
    · intro hq
      obtain ⟨i,hi⟩ := mem_iUnion.mp (front q hq)
      have entered : q∈γ i '' S i ∪ ⋃p∈R i,γ i '' Ioo p.1 p.2 := (describe i) ▸ hi
      rcases entered with mark|middle
      · exact Or.inl ⟨mem_iUnion.mpr ⟨i,mark⟩,hq⟩
      · obtain ⟨p,hp⟩ := mem_iUnion.mp middle
        obtain ⟨pr,hit⟩ := mem_iUnion.mp hp
        have all : γ i '' Ioo p.1 p.2⊆closure F := by
          rcases any_open_edge_of_the_actual_contour_arrangement_is_either_entirely_incident_to_each_original_face_or_disjoint_from_its_closure
            (P:=P) (D:=D) (r:=r) i bds p.1 p.2
            (fun t ht=>fullArc i p pr ⟨t,Ioo_subset_Icc_self ht,rfl⟩) (noCross i p pr) x with yes|no
          · exact yes
          · exact (Set.disjoint_left.mp no hit hq.1).elim
        exact Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨p,mem_iUnion.mpr
          ⟨⟨pr,all⟩,image_mono Ioo_subset_Icc_self hit⟩⟩⟩)
    · rintro (hz|he)
      · exact hz.2
      · obtain ⟨i,hi⟩ := mem_iUnion.mp he
        obtain ⟨p,hp⟩ := mem_iUnion.mp hi
        obtain ⟨pr,h⟩ := mem_iUnion.mp hp
        exact onFront i p pr h
  let J := Σ i : I,↥(Good i)
  letI : ∀i : I,Fintype (Good i) := fun i=>(fg i).fintype
  let K (j : J) := Icc j.2.val.1 j.2.val.2
  let angular (j : J) := D j.1.val
  let p (j : J) := r j.1.val
  have readable (j : J) (t : ℝ) (ht : t∈K j) :
      (angular j).realCircle (p j) t∈(D k).chart.source :=
    stay (onFront j.1 j.2.val j.2.property ⟨t,ht,rfl⟩).1
  obtain ⟨proj,bproj,_,projection⟩ :=
    the_actual_compact_angular_arcs_in_one_genuine_face_chart_have_only_finitely_many_critical_points_in_one_and_the_same_projection
      (D k) angular p K (native k) (fun j=>native j.1.val) (fun j=>bds j.1)
      (fun _=>isCompact_Icc) readable ∅ Set.countable_empty 0 1 zero_lt_one
  refine ⟨⟨⟨k,hk⟩,stay,compact,Z,fz,Good,fg,entire,?_,proj,bproj,?_⟩⟩
  · intro i p hp
    exact ⟨(arcs i p hp.1).2.2.1,(arcs i p hp.1).2.2.2.2⟩
  · intro i p hp
    exact projection ⟨i,⟨p,hp⟩⟩

#print axioms every_actual_native_complementary_face_has_its_exact_finite_original_arc_boundary_in_one_actual_projection
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

