import C30RSeatSpin.OriginalPhysicalTheActualCompactAngularSurfaceHasItsOwnFiniteEmbeddedSkeletonWithExactPolygonComplementR3

/-! In its genuine interval coordinate an angular edge has arbitrarily
small connected open-edge pieces near every point of the closed edge,
also at either of its own geometric endpoints. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology Metric
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem ActualNativePhysicalAngularGraphEdge.near_each_closure_point_one_actual_open_room_leaves_the_same_edge_interior_preconnected
    {X : Type*} [TopologicalSpace X] {O : Set X}
    (B : ActualNativePhysicalAngularGraphEdge O) {p : X} (hp : p∈closure O)
    {N : Set X} (no : IsOpen N) (pn : p∈N) :
    ∃ V : Set X,IsOpen V ∧ p∈V ∧ V⊆N ∧ IsPreconnected (O∩V) := by
  let I := Icc B.left B.right
  let P : closure O := ⟨p,hp⟩
  let q : I := B.arc.symm P
  let toX (t : I) := (B.arc t).val
  have Tc : Continuous toX := continuous_subtype_val.comp B.arc.continuous
  have endq : toX q=p := congrArg Subtype.val (B.arc.apply_symm_apply P)
  have qN : q∈toX ⁻¹' N := (show toX q∈N from endq.symm ▸ pn)
  obtain ⟨δ,dpos,small⟩ := Metric.isOpen_iff.mp (no.preimage Tc) q qN
  let Z : Set (closure O) := B.arc.symm ⁻¹' ball q δ
  have zo : IsOpen Z := isOpen_ball.preimage B.arc.symm.continuous
  obtain ⟨A,ao,ar⟩ := isOpen_induced_iff.mp zo
  have pa : p∈A := by
    have h : P∈Z := mem_ball_self dpos
    exact (show P∈Subtype.val ⁻¹' A from ar.symm ▸ h)
  have inN (x : X) (hx : x∈closure O) (ax : x∈A) : x∈N := by
    let y : closure O := ⟨x,hx⟩
    have inZ : y∈Z := ar ▸ ax
    have toN := small inZ
    change (B.arc (B.arc.symm y)).val∈N at toN
    rwa [B.arc.apply_symm_apply] at toN
  let V := A∩N
  let J := Ioo B.left B.right∩ball q.val δ
  have cv : Convex ℝ J := convex_Ioo _ _ |>.inter (convex_ball _ _)
  let lift (t : J) : I := ⟨t.val,Ioo_subset_Icc_self t.property.1⟩
  have cLift : Continuous lift := continuous_subtype_val.subtype_mk _
  letI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp cv.isPreconnected
  let F (t : J) := toX (lift t)
  have fc : Continuous F := Tc.comp cLift
  have rangeRead : range F=O∩V := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      have xO : F t∈O := B.interior_exact ▸ ⟨lift t,t.property.1,rfl⟩
      have bb : B.arc (lift t)∈Z := by
        change B.arc.symm (B.arc (lift t))∈ball q δ
        rw [B.arc.symm_apply_apply]
        exact t.property.2
      have ax : F t∈A := (show B.arc (lift t)∈Subtype.val ⁻¹' A from ar.symm ▸ bb)
      exact ⟨xO,ax,inN _ (subset_closure xO) ax⟩
    · rintro ⟨xO,ax,_⟩
      have x' : x∈toX '' (Subtype.val ⁻¹' Ioo B.left B.right) := B.interior_exact.symm ▸ xO
      obtain ⟨t,ti,rfl⟩ := x'
      have zt : B.arc t∈Z := ar ▸ ax
      change B.arc.symm (B.arc t)∈ball q δ at zt
      rw [B.arc.symm_apply_apply] at zt
      let u : J := ⟨t.val,ti,zt⟩
      exact ⟨u,rfl⟩
  exact ⟨V,ao.inter no,⟨pa,pn⟩,inter_subset_right,rangeRead ▸ isPreconnected_range fc⟩

#print axioms ActualNativePhysicalAngularGraphEdge.near_each_closure_point_one_actual_open_room_leaves_the_same_edge_interior_preconnected
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
