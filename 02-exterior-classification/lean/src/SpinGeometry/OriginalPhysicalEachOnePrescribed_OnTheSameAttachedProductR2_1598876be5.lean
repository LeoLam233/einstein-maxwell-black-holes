import C30RSeatSpin.OriginalPhysicalTheSameFiniteSignedProductHasOneUnscaledRadiusForEveryActualConvexAngularChartR2
import C30RSeatSpin.OriginalPhysicalEveryActualCompactFiniteAngularBodyKeepsItsNativeSmallRoomCoverAndLiteralUnscaledProductCoordinatesR2

/-! Restrict the actual signed product of one already attached face to
one chosen original angular chart. All projection identities occur in
this same topological attachment. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Topology TopologicalSpace SpinEnd SpinEnd.C30RSeatSpin Tod4
open scoped Topology Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "ax" => EMClassification.Tod3.C30RSeatFlux.originalCylinderAxisCL

theorem c30rTod2_one_prescribed_convex_mark_on_the_same_actual_attached_signed_product_keeps_its_real_crossing_and_exact_original_positive_incidence
    {X Q Y:Type*}[TopologicalSpace X][TopologicalSpace Q][TopologicalSpace Y]
    (U:Set X)(uo:IsOpen U)(a L:ℝ)(ap:0<a)
    (J:U≃ₜY×Ioo (-(1/2:ℝ)) (1/2))
    (p:X→Q)(r:X→ℝ)(ρ:X≃ₜX)(keep:∀x:U,ρ x.val∈U)
    (inv:∀x:U,(J ⟨ρ x.val,keep x⟩).1=(J x).1 ∧ (J ⟨ρ x.val,keep x⟩).2.val= -(J x).2.val)
    (read:∀x:U,(J x).2.val=r x.val)
    (V₀:Set Q)(R:V₀≃ₜY×Ico (0:ℝ) L)(attach:Y×Ico (0:ℝ) L→Q)
    (atRead:∀q:V₀,attach (R q)=q.val)
    (physical:∀x:U,∃h:p x.val∈V₀,(J x).1=(R ⟨p x.val,h⟩).1 ∧ (R ⟨p x.val,h⟩).2.val=2*a*|r x.val|)
    (y:Y)(θ:OpenPartialHomeomorph Y Ω)(cv:Convex ℝ θ.target):
    ∃f:OpenPartialHomeomorph X V,
      (∀x,x∈f.source↔∃h:x∈U,(J ⟨x,h⟩).1∈θ.source) ∧
      f.target=ax⁻¹' (Ioo (-a) a×ˢθ.target) ∧ Convex ℝ f.target ∧
      (∀x:U,ax (f x.val)=(2*a*(J x).2.val,θ (J x).1)) ∧
      (∀x∈f.source,ρ x∈f.source ∧ f (ρ x)=actualGraphFaceReflect (f x)) ∧
      (∀x∈f.source,0<r x↔0<(ax (f x)).1) ∧
      ∀x∈f.source,∀(h:0<(ax (f x)).1)(l:(ax (f x)).1<L),
        p x=attach (θ.symm (ax (f x)).2,⟨(ax (f x)).1,h.le,l⟩):=by
  obtain ⟨_,_,per⟩:=c30rTod2_the_same_exact_signed_material_product_admits_its_actual_unscaled_reflection_chart_on_each_open_convex_angular_foot
    U uo a ap y J ax
  obtain ⟨f,src,tgt,conv,coord,_,flip⟩:=per θ cv
  refine ⟨f,src,tgt,conv,coord,?_,?_,?_⟩
  · intro x hx
    obtain ⟨hit,eq⟩:=flip ρ keep inv x hx
    exact ⟨hit,EMClassification.Tod3.C30RSeatFlux.originalCylinderAxisCL.injective (eq.trans
      (c30rTod2_the_unscaled_regular_product_slots_and_reflection_are_exactly_the_real_original_signed_spatial_coordinates.2.2 _).symm)⟩
  · intro x hx
    obtain ⟨hu,_⟩:=(src x).mp hx
    have w:(ax (f x)).1=2*a*r x:=(congrArg Prod.fst (coord ⟨x,hu⟩)).trans
      (congrArg (fun t:ℝ=>2*a*t) (read ⟨x,hu⟩))
    rw [w]
    exact (mul_pos_iff_of_pos_left (mul_pos (by norm_num) ap)).symm
  · intro x hx h l
    obtain ⟨hu,ha⟩:=(src x).mp hx
    obtain ⟨hv,ang,rad⟩:=physical ⟨x,hu⟩
    have c:=coord ⟨x,hu⟩
    have rx:(ax (f x)).1=2*a*r x:=(congrArg Prod.fst c).trans (congrArg (fun t:ℝ=>2*a*t) (read ⟨x,hu⟩))
    have rp:0<r x:=(mul_pos_iff_of_pos_left (mul_pos (by norm_num) ap)).mp (rx ▸ h)
    have u:θ.symm (ax (f x)).2=(R ⟨p x,hv⟩).1:=by
      rw [congrArg Prod.snd c,θ.left_inv ha]
      exact ang
    have v:(ax (f x)).1=(R ⟨p x,hv⟩).2.val:=by rw [rx,rad,abs_of_pos rp]
    have rs:(θ.symm (ax (f x)).2,⟨(ax (f x)).1,h.le,l⟩)=R ⟨p x,hv⟩:=Prod.ext u (Subtype.ext v)
    rw [rs]
    exact (atRead ⟨p x,hv⟩).symm

end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
#print axioms EMClassification.Tod3.SpinObstruction.C30RSeatSpin.c30rTod2_one_prescribed_convex_mark_on_the_same_actual_attached_signed_product_keeps_its_real_crossing_and_exact_original_positive_incidence
