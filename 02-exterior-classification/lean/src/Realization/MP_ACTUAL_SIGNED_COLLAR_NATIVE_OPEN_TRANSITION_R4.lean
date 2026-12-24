import TOD2_REALIZATION_MP_ACTUAL_POSITIVE_COLLAR_HOMEOMORPH_TO_ORIGINAL_EXTERIOR_R4

/-! The positive native MP collar and its original Cartesian
marked puncture are attached by an actual open partial
homeomorphism, defined by their already verified physical inverse. -/
namespace EMClassification.ConverseGlue
open Set Function TopologicalSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

def actualOpenPartialHomeomorphFromRestrictedHomeomorph
    {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (s:Opens X) (t:Opens Y) (H:s≃ₜ t) (x₀:X) (y₀:Y) : OpenPartialHomeomorph X Y := by
  classical
  let f:=fun x:X=>if h:x∈s then (H ⟨x,h⟩).val else y₀
  let g:=fun y:Y=>if h:y∈t then (H.symm ⟨y,h⟩).val else x₀
  have F (x:s):f x.val=(H x).val:=dite_eq_left x.property
  have G (y:t):g y.val=(H.symm y).val:=dite_eq_left y.property
  have fm : MapsTo f (s:Set X) (t:Set Y) := by
    intro x X
    rw [F ⟨x,X⟩]
    exact (H ⟨x,X⟩).property
  have gm : MapsTo g (t:Set Y) (s:Set X) := by
    intro y Y'
    rw [G ⟨y,Y'⟩]
    exact (H.symm ⟨y,Y'⟩).property
  have L : LeftInvOn g f (s:Set X) := by
    intro x X
    rw [F ⟨x,X⟩,G (H ⟨x,X⟩)]
    exact congrArg Subtype.val (H.left_inv ⟨x,X⟩)
  have R : LeftInvOn f g (t:Set Y) := by
    intro y Y'
    rw [G ⟨y,Y'⟩,F (H.symm ⟨y,Y'⟩)]
    exact congrArg Subtype.val (H.right_inv ⟨y,Y'⟩)
  have Cf : ContinuousOn f (s:Set X) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun x:s=>f x.val)
    rw [show (fun x:s=>f x.val) = (fun x:s=>(H x).val) from funext F]
    exact continuous_subtype_val.comp H.continuous
  have Cg : ContinuousOn g (t:Set Y) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun y:t=>g y.val)
    rw [show (fun y:t=>g y.val) = (fun y:t=>(H.symm y).val) from funext G]
    exact continuous_subtype_val.comp H.symm.continuous
  exact
    { toPartialEquiv :=
        { toFun := f, invFun := g, source := s, target := t
          map_source' := fm, map_target' := gm, left_inv' := L, right_inv' := R }
      open_source := s.isOpen
      open_target := t.isOpen
      continuousOn_toFun := Cf
      continuousOn_invFun := Cg }

end
end EMClassification.ConverseGlue

namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse ConverseGlue
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {k:ℕ}

abbrev MPActualSignedCollar (δ:ℝ) := KNTrueOpenProduct (knSignedOpenRadial (-δ) δ)

def mpActualSignedCollarPositivePart (δ:ℝ) : Opens (MPActualSignedCollar δ) :=
  ⟨{x|0<x.2.1.val},isOpen_lt continuous_const
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))⟩

def mpActualPositivePartReadsSamePhysicalRadialBand (δ:ℝ) (d:0<δ) :
    mpActualSignedCollarPositivePart δ ≃ₜ MPActualPositiveCollar δ := by
  let X:=mpActualSignedCollarPositivePart δ
  let Y:=MPActualPositiveCollar δ
  let f:X→Y:=fun x=>(x.val.1,⟨x.val.2.1.val,⟨x.property,x.val.2.1.property.2⟩⟩,x.val.2.2)
  let g:Y→X:=fun y=>⟨(y.1,⟨y.2.1.val,⟨(neg_lt_zero.mpr d).trans y.2.1.property.1,y.2.1.property.2⟩⟩,
    y.2.2),y.2.1.property.1⟩
  have cf : Continuous f :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      (((continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  have cg : Continuous g :=
    (continuous_fst.prodMk
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).subtype_mk _).prodMk
        (continuous_snd.comp continuous_snd))).subtype_mk _
  exact ⟨⟨f,g,fun _=>rfl,fun _=>rfl⟩,cf,cg⟩

def mpActualSignedPhysicalExteriorTransition
    (P:MPCenters k) (i:Fin k) (ε δ:ℝ) (d:0<δ) (n:KNUnitDirection)
    (sep:∀r∈Ioo (0:ℝ) δ,∀n:KNUnitDirection,∀j:Fin k,j≠i→
      P.actualMPBlowupPosition i r n.val≠P.center j) :
    OpenPartialHomeomorph (MPActualSignedCollar δ) P.actualMPExteriorOpen :=
  let H:=P.mpActualOriginalPositiveCollarHomeomorph i ε δ sep
  let a:MPActualPositiveCollar δ:=(0,⟨δ/2,⟨half_pos d,half_lt_self d⟩⟩,n)
  let b:MPActualSignedCollar δ:=(0,⟨0,⟨neg_lt_zero.mpr d,d⟩⟩,n)
  actualOpenPartialHomeomorphFromRestrictedHomeomorph
    (mpActualSignedCollarPositivePart δ) (P.mpActualOriginalCenterNearExterior i δ)
    ((mpActualPositivePartReadsSamePhysicalRadialBand δ d).trans H) b (H a).val

theorem mp_actual_signed_physical_exterior_transition_source_and_target
    (P:MPCenters k) (i:Fin k) (ε δ:ℝ) (d:0<δ) (n:KNUnitDirection)
    (sep:∀r∈Ioo (0:ℝ) δ,∀n:KNUnitDirection,∀j:Fin k,j≠i→
      P.actualMPBlowupPosition i r n.val≠P.center j) :
    let e:=P.mpActualSignedPhysicalExteriorTransition i ε δ d n sep
    e.source=mpActualSignedCollarPositivePart δ ∧ e.target=P.mpActualOriginalCenterNearExterior i δ :=
  ⟨rfl,rfl⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.ConverseGlue.actualOpenPartialHomeomorphFromRestrictedHomeomorph
#print axioms EMClassification.MPCenters.mpActualPositivePartReadsSamePhysicalRadialBand
#print axioms EMClassification.MPCenters.mp_actual_signed_physical_exterior_transition_source_and_target
