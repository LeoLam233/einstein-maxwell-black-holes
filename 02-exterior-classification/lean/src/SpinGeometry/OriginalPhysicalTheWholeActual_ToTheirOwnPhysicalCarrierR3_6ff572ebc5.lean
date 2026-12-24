import C30RSeatSpin.OriginalPhysicalOneWholeOriginalAngularFaceHasAllItsFinitePolygonCellsAndActualCutEdges

/-! Transfer the true polygon and interval pieces back through the same
native angular chart. Compact closure stays inside that very chart, so
no spurious chart boundary appears. The ends of every added vertical
cut go to the original face frontier, not to a newly marked surface.
-/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "E" => OriginalNativeAnglePlane

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem the_actual_invertible_angular_chart_pulls_the_whole_compact_piece_and_its_genuine_closure_back_to_the_original_carrier
    (e : OpenPartialHomeomorph X E) (W : Set E)
    (compact : IsCompact (closure W)) (room : closure W⊆e.target) :
    closure (e.symm '' W)=e.symm '' closure W ∧
      ∃ h : closure W ≃ₜ closure (e.symm '' W),∀ y,(h y).val=e.symm y.val := by
  have C : IsCompact (e.symm '' closure W) := compact.image_of_continuousOn (e.continuousOn_symm.mono room)
  have eq : closure (e.symm '' W)=e.symm '' closure W := by
    apply le_antisymm (closure_minimal (image_mono subset_closure) C.isClosed)
    rintro _ ⟨y,hy,rfl⟩
    apply _root_.mem_closure_iff.mpr
    intro D Do near
    have O : IsOpen (e.target ∩ e.symm ⁻¹' D) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target Do
    obtain ⟨t,ht,hW⟩ := (_root_.mem_closure_iff.mp hy) _ O ⟨room hy,near⟩
    exact ⟨e.symm t,ht.2,⟨t,hW,rfl⟩⟩
  let f (y : closure W) : closure (e.symm '' W) := ⟨e.symm y.val,eq.symm ▸ ⟨y.val,y.property,rfl⟩⟩
  have fC : Continuous f := (continuousOn_iff_continuous_domRestrict.mp (e.continuousOn_symm.mono room)).subtype_mk _
  have inj : Injective f := fun a b h=>Subtype.ext
    (e.symm.injOn (room a.property) (room b.property) (congrArg Subtype.val h))
  have onto : Surjective f := by
    intro y
    have yz : y.val∈e.symm '' closure W := eq ▸ y.property
    obtain ⟨z,hz,ep⟩ := yz
    exact ⟨⟨z,hz⟩,Subtype.ext ep⟩
  let I := Equiv.ofBijective f ⟨inj,onto⟩
  letI : CompactSpace (closure W) := isCompact_iff_compactSpace.mp compact
  have cx : Continuous I := fC
  exact ⟨eq,cx.homeoOfEquivCompactToT2,fun _=>rfl⟩

theorem ActualProjectedAngularFaceRoster.each_whole_actual_planar_cell_pulls_back_to_the_same_original_physical_face
    {F : Set X} (R : ActualProjectedAngularFaceRoster F) {W : Set E}
    (A : ActualMarkedSlabBandPrice (R.read '' F) W) :
    let O := R.read.symm '' W
    IsOpen O ∧ O.Nonempty ∧ IsPreconnected O ∧ O⊆F ∧
      ∃ a b : ℝ,∃ L K : Bool,let P := originalActualConvexVerticalPolygon a b L K
      IsCompact P ∧ Convex ℝ P ∧ Nonempty (P ≃ₜ closure O) := by
  intro O
  have sub : closure W⊆R.read '' closure F := R.closure_exact ▸ closure_mono A.insideOriginalFace
  have room : closure W⊆R.read.target := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := sub hy
    exact R.read.map_source (R.sameRoom hp)
  have Oeq : O=R.read.source∩R.read ⁻¹' W := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      have target := room (subset_closure hy)
      exact ⟨R.read.map_target target,by change R.read (R.read.symm y)∈W; rwa [R.read.right_inv target]⟩
    · rintro ⟨hx,hw⟩
      exact ⟨R.read x,hw,R.read.left_inv hx⟩
  have stays : O⊆F := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := A.insideOriginalFace hz
    rwa [R.read.left_inv (R.sameRoom (subset_closure hx))]
  have con : IsPreconnected O := A.connectedBand.image _ (R.read.continuousOn_symm.mono (subset_closure.trans room))
  obtain ⟨a,b,L,K,Kc,Kv,iso0,read⟩ := A.polygonModel
  let P := originalActualConvexVerticalPolygon a b L K
  letI : CompactSpace P := isCompact_iff_compactSpace.mp Kc
  let map (t : P) : E := (iso0 t).val
  have mc : Continuous map := continuous_subtype_val.comp iso0.continuous
  have c : IsCompact (closure W) := by
    have both : map '' univ=closure W := by
      ext z
      constructor
      · rintro ⟨y,_,rfl⟩
        exact (iso0 y).property
      · intro hz
        exact ⟨iso0.symm ⟨z,hz⟩,mem_univ _,by
          change (iso0 (iso0.symm ⟨z,hz⟩)).val=z
          rw [iso0.apply_symm_apply]⟩
    exact both ▸ isCompact_univ.image mc
  obtain ⟨_,back,_⟩ := the_actual_invertible_angular_chart_pulls_the_whole_compact_piece_and_its_genuine_closure_back_to_the_original_carrier
    R.read W c room
  exact ⟨Oeq.symm ▸ R.read.continuousOn.isOpen_inter_preimage R.read.open_source A.openBand,
    A.inhabitedBand.image _,con,stays,a,b,L,K,Kc,Kv,⟨iso0.trans back⟩⟩

theorem ActualProjectedAngularFaceRoster.the_true_vertical_edge_pulls_back_with_both_endpoints_on_the_original_frontier
    {F : Set X} (R : ActualProjectedAngularFaceRoster F)
    (x l h : ℝ) (lh : l<h)
    (inside : (fun y:ℝ=>(x,y)) '' Ioo l h⊆R.read '' F)
    (left : (x,l)∈frontier (R.read '' F)) (right : (x,h)∈frontier (R.read '' F))
    (closed : closure ((fun y:ℝ=>(x,y)) '' Ioo l h)=(fun y:ℝ=>(x,y)) '' Icc l h)
    (e : Icc l h ≃ₜ ((fun y:ℝ=>(x,y)) '' Icc l h))
    (read : ∀ t,(e t).val=(x,t.val)) :
    let O := R.read.symm '' ((fun y:ℝ=>(x,y)) '' Ioo l h)
    O.Nonempty ∧ O⊆F ∧ closure O \ O⊆frontier F ∧
      ∃ f : Icc l h ≃ₜ closure O,∀t,(f t).val=R.read.symm (x,t.val) := by
  intro O
  let line (y : ℝ) : E := (x,y)
  let W := line '' Ioo l h
  have cont : Continuous line := continuous_const.prodMk continuous_id
  have cW : IsCompact (closure W) := closed.symm ▸ isCompact_Icc.image cont
  have sub : closure W⊆R.read '' closure F := R.closure_exact ▸ closure_mono inside
  have room : closure W⊆R.read.target := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := sub hy
    exact R.read.map_source (R.sameRoom hp)
  obtain ⟨eq,back,same⟩ :=
    the_actual_invertible_angular_chart_pulls_the_whole_compact_piece_and_its_genuine_closure_back_to_the_original_carrier
      R.read W cW room
  have a : O.Nonempty := ((nonempty_Ioo.mpr lh).image line).image R.read.symm
  have all : O⊆F := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨z,hz,rfl⟩ := inside hp
    rwa [R.read.left_inv (R.sameRoom (subset_closure hz))]
  have endpoints : closure O \ O⊆frontier F := by
    rintro z ⟨zcl,out⟩
    have eq' : closure O=R.read.symm '' (line '' Icc l h) := eq.trans (congrArg _ closed)
    obtain ⟨y,⟨t,ht,rfl⟩,rfl⟩ := eq' ▸ zcl
    have notin : t∉Ioo l h := fun ht=>out ⟨line t,⟨t,ht,rfl⟩,rfl⟩
    have atFront : line t∈frontier (R.read '' F) := by
      by_cases lT : t=l
      · simpa [line,lT] using left
      · have z : t=h := by
          by_contra hh
          exact notin ⟨lt_of_le_of_ne ht.1 (Ne.symm lT),lt_of_le_of_ne ht.2 hh⟩
        simpa [line,z] using right
    rw [R.frontier_exact] at atFront
    obtain ⟨y,hy,eq'⟩ := atFront
    have yy : R.read.symm (line t)=y := by rw [←eq',R.read.left_inv (R.sameRoom hy.1)]
    exact yy.symm ▸ hy
  let J : (line '' Icc l h) ≃ₜ closure W := Homeomorph.setCongr closed.symm
  let f : Icc l h ≃ₜ closure O := (e.trans J).trans back
  exact ⟨a,all,endpoints,f,fun t=>(same (J (e t))).trans (congrArg R.read.symm (read t))⟩


theorem the_recorded_convex_polygon_of_a_true_open_native_angular_cell_has_positive_horizontal_width
    (W : Set E) (Wo : IsOpen W) (Wn : W.Nonempty) {a b : ℝ} {L R : Bool}
    (e : (originalActualConvexVerticalPolygon a b L R) ≃ₜ closure W) :
    a<b := by
  obtain ⟨p,hp⟩ := Wn
  obtain ⟨δ,pos,near⟩ := Metric.isOpen_iff.mp Wo p hp
  let q : E := (p.1+δ/2,p.2)
  have qIn : q∈Metric.ball p δ := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    change dist (p.1+δ/2) p.1<δ ∧ dist p.2 p.2<δ
    rw [dist_self,Real.dist_eq,show p.1+δ/2-p.1=δ/2 from by ring,abs_of_nonneg (by positivity)]
    exact ⟨by linarith,pos⟩
  have pq : p≠q := by
    intro same
    have h : p.1=p.1+δ/2 := congrArg Prod.fst same
    linarith
  let p' : closure W := ⟨p,subset_closure hp⟩
  let q' : closure W := ⟨q,subset_closure (near qIn)⟩
  let a₀ := e.symm p'
  let b₀ := e.symm q'
  have ab : a≤b := a₀.property.1.1.trans a₀.property.1.2
  apply lt_of_le_of_ne ab
  intro same
  have single (x : originalActualConvexVerticalPolygon a b L R) : x.val=(a,0) := by
    have x0 : x.val.1=a := le_antisymm (same.symm ▸ x.property.1.2) x.property.1.1
    have x2 := x.property.2.2
    have upper : x.val.2≤0 := by
      have zeroW : originalPlanarVerticalModelWidth a b L R a=0 := by
        rw [←same]
        simp [originalPlanarVerticalModelWidth]
      rwa [x0,zeroW] at x2
    exact Prod.ext x0 (le_antisymm upper x.property.2.1)
  exact pq (congrArg Subtype.val (e.symm.injective (Subtype.ext ((single a₀).trans (single b₀).symm))))

#print axioms the_recorded_convex_polygon_of_a_true_open_native_angular_cell_has_positive_horizontal_width
#print axioms the_actual_invertible_angular_chart_pulls_the_whole_compact_piece_and_its_genuine_closure_back_to_the_original_carrier
#print axioms ActualProjectedAngularFaceRoster.each_whole_actual_planar_cell_pulls_back_to_the_same_original_physical_face
#print axioms ActualProjectedAngularFaceRoster.the_true_vertical_edge_pulls_back_with_both_endpoints_on_the_original_frontier
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin

