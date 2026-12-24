import integration_tod3.SpinActualTheWholeOriginalFourDimensionalDOCProducesItsMarkedHalfSpinBundleFromTheGeometricCoreAndItsSphericalTails

namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function Tod4 SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {X Y I:Type*} [TopologicalSpace X] [TopologicalSpace Y]

def actualSpinTrueOpenTailAbovePhysicalHeight (C:ActualTopologicalProductCollar X Y) (b:ℝ) : TopologicalSpace.Opens X:=
  ⟨Subtype.val '' {v:C.U|b<(C.coordinates v).2.val},
    C.U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_snd.comp C.coordinates.continuous)))⟩

theorem actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate
    (C:ActualTopologicalProductCollar X Y) (b:ℝ) (x:X):
    x∈(actualSpinTrueOpenTailAbovePhysicalHeight C b:Set X) ↔ ∃h:x∈(C.U:Set X),b<(C.coordinates ⟨x,h⟩).2.val := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v.property,hv⟩
  · rintro ⟨h,hv⟩
    exact ⟨⟨x,h⟩,hv,rfl⟩

def actualSpinTrueDeepTailOriginalCoordinates (C:ActualTopologicalProductCollar X Y) (b:ℝ) (hb:C.lower<b) :
    (actualSpinTrueOpenTailAbovePhysicalHeight C b)≃ₜY×Ioi b := by
  let V:=actualSpinTrueOpenTailAbovePhysicalHeight C b
  let inside:=fun z:V=>((actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate C b z.val).mp z.property)
  let incl:V→C.U:=fun z=>⟨z.val,(inside z).choose⟩
  let lower:Ioi b→Ioi C.lower:=fun t=>⟨t.val,hb.trans t.property⟩
  let u:V→Y×Ioi b:=fun z=>((C.coordinates (incl z)).1,⟨(C.coordinates (incl z)).2.val,(inside z).choose_spec⟩)
  let v:Y×Ioi b→C.U:=fun z=>C.coordinates.symm (z.1,lower z.2)
  have hi (z:Y×Ioi b):b<(C.coordinates (v z)).2.val:=by rw [show C.coordinates (v z)=(z.1,lower z.2) from C.coordinates.apply_symm_apply _];exact z.2.property
  let w:Y×Ioi b→V:=fun z=>⟨(v z).val,⟨v z,hi z,rfl⟩⟩
  have ic:Continuous incl:=continuous_subtype_val.subtype_mk _
  have lc:Continuous lower:=continuous_subtype_val.subtype_mk _
  have ec:Continuous (C.coordinates ∘ incl):=C.coordinates.continuous.comp ic
  have vc:Continuous v:=C.coordinates.symm.continuous.comp (continuous_fst.prodMk (lc.comp continuous_snd))
  refine {toFun:=u,invFun:=w,left_inv:=?_,right_inv:=?_,continuous_toFun:=?_,continuous_invFun:=?_}
  · intro z
    apply Subtype.ext
    have eq:(u z).1=(C.coordinates (incl z)).1:=rfl
    have rt:lower (u z).2=(C.coordinates (incl z)).2:=Subtype.ext rfl
    change (C.coordinates.symm ((u z).1,lower (u z).2)).val=z.val
    rw [eq,rt,Prod.mk.eta,C.coordinates.symm_apply_apply]
  · intro z
    have vi:incl (w z)=v z:=Subtype.ext rfl
    have eq:C.coordinates (incl (w z))=(z.1,lower z.2):=vi ▸ C.coordinates.apply_symm_apply _
    apply Prod.ext
    · change (C.coordinates (incl (w z))).1=z.1
      exact congrArg (fun t:Y×Ioi C.lower=>t.1) eq
    · exact Subtype.ext (congrArg (fun p:Y×Ioi C.lower=>p.2.val) eq)
  · exact (continuous_fst.comp ec).prodMk ((continuous_subtype_val.comp (continuous_snd.comp ec)).subtype_mk _)
  · exact (continuous_subtype_val.comp vc).subtype_mk _

theorem actual_spin_the_genuine_deep_tail_coordinate_identifies_the_original_angular_point_and_unmodified_height
    (C:ActualTopologicalProductCollar X Y) (b:ℝ) (hb:C.lower<b) (v:actualSpinTrueOpenTailAbovePhysicalHeight C b)
    (h:v.val∈(C.U:Set X)):
    (actualSpinTrueDeepTailOriginalCoordinates C b hb v).1=(C.coordinates ⟨v.val,h⟩).1 ∧
      (actualSpinTrueDeepTailOriginalCoordinates C b hb v).2.val=(C.coordinates ⟨v.val,h⟩).2.val := ⟨rfl,rfl⟩

theorem actual_spin_the_original_clipped_core_projection_sends_every_deep_point_to_its_own_same_angle_at_the_cut_height
    (C:I→ActualTopologicalProductCollar X Y) (b:I→ℝ) (hb:∀i,(C i).lower<b i)
    (sep:Pairwise (fun i j=>Disjoint ((C i).U:Set X) ((C j).U:Set X))) (J:Finset I)
    (i:I) (hi:i∈J) (v:actualSpinTrueOpenTailAbovePhysicalHeight (C i) (b i)):
    ((actualSpinMarkedOriginalTruncationProjection C b hb sep J) v.val).val=
      ((C i).coordinates.symm ((actualSpinTrueDeepTailOriginalCoordinates (C i) (b i) (hb i) v).1,⟨b i,hb i⟩)).val := by
  classical
  obtain ⟨hv,high⟩:=(actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate (C i) (b i) v.val).mp v.property
  let r:=actualSpinMarkedOriginalTruncationProjection C b hb sep J
  have r0:(r v.val).val=actualSpinOriginalSimultaneousCutoffPoint C b hb J v.val:=
    (actual_spin_finite_original_physical_collars_strongly_retract_to_the_same_marked_core_point C b hb sep J).choose_spec.1 _
  have ex:∃j∈J,v.val∈(C j).U:=⟨i,hi,hv⟩
  have label:ex.choose=i:=by
    by_contra no
    exact Set.disjoint_left.mp (sep no) ex.choose_spec.2 hv
  unfold actualSpinOriginalSimultaneousCutoffPoint at r0
  rw [dite_eq_left ex] at r0
  have one:=r0.trans (congrArg (fun j=>(C j).clampToCore (b j) (hb j) v.val) label)
  rw [(C i).clamp_formula_inside _ _ _ hv] at one
  apply one.trans
  apply congrArg (fun t=>((C i).coordinates.symm t).val)
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact min_eq_right high.le

#print axioms actual_spin_the_genuine_deep_tail_coordinate_identifies_the_original_angular_point_and_unmodified_height
#print axioms actual_spin_the_original_clipped_core_projection_sends_every_deep_point_to_its_own_same_angle_at_the_cut_height
end
end EMClassification.Tod3.SpinObstruction