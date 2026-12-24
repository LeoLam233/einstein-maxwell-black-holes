import integration_tod3.SpinActualTruncatedCoreSimplyConnected
import Mathlib.Topology.Homotopy.Equiv

/-! Shrink the actual unbounded physical end to a finite-height
cross-section through its own angular coordinate. The member at
time t is min(s,b)+(1-t)(s-min(s,b)); clamping this member gives
the same real core point for every homotopy time. Continuity across
the apparent outer edge of the open collar follows from closed tails. -/
namespace EMClassification.Tod3.SpinObstruction.ActualTopologicalProductCollar
open Set Function Filter
open scoped Topology unitInterval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]

def actualSpinCollarHeightDuringRetraction (s b:ℝ) (t:unitInterval) : ℝ:=
  min s b+(1-t.val)*(s-min s b)

theorem actual_spin_collar_interpolation_keeps_its_real_clipped_height
    (s b:ℝ) (t:unitInterval) :
    min s b≤actualSpinCollarHeightDuringRetraction s b t ∧
      min (actualSpinCollarHeightDuringRetraction s b t) b=min s b := by
  have gain:0≤(1-t.val)*(s-min s b):=mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr (min_le_left _ _))
  have le:min s b≤actualSpinCollarHeightDuringRetraction s b t:=le_add_of_nonneg_right gain
  refine ⟨le,?_⟩
  rcases le_total s b with h|h
  · simp only [actualSpinCollarHeightDuringRetraction,min_eq_left h,sub_self,mul_zero,add_zero]
  · have hl:b≤actualSpinCollarHeightDuringRetraction s b t:=(le_of_eq (min_eq_right h).symm).trans le
    rw [min_eq_right hl,min_eq_right h]

def actualSpinMovingCollarCoordinates (C:ActualTopologicalProductCollar X Y) (b:ℝ) (hb:C.lower<b)
    (t:unitInterval) (z:Y×Ioi C.lower) : Y×Ioi C.lower :=
  (z.1,⟨actualSpinCollarHeightDuringRetraction z.2.val b t,(lt_min z.2.property hb).trans_le
    (actual_spin_collar_interpolation_keeps_its_real_clipped_height _ _ _).1⟩)

def actualSpinMoveOnPhysicalCollar (C:ActualTopologicalProductCollar X Y) (b:ℝ) (hb:C.lower<b)
    (v:unitInterval×X) : X:=by
  classical
  exact if h:v.2∈C.U then (C.coordinates.symm (C.actualSpinMovingCollarCoordinates b hb v.1 (C.coordinates ⟨v.2,h⟩))).val else v.2

theorem actual_spin_moving_point_remains_in_the_same_original_collar
    (C:ActualTopologicalProductCollar X Y) (b:ℝ) (hb:C.lower<b) (t:unitInterval)
    {x:X} (h:x∈C.U) : C.actualSpinMoveOnPhysicalCollar b hb (t,x)∈C.U := by
  unfold actualSpinMoveOnPhysicalCollar
  rw [dite_eq_left h]
  exact (C.coordinates.symm _).property

theorem actual_spin_moving_point_outside_the_collar_stays_fixed
    (C:ActualTopologicalProductCollar X Y) (b:ℝ) (hb:C.lower<b) (t:unitInterval)
    {x:X} (h:x∉C.U) : C.actualSpinMoveOnPhysicalCollar b hb (t,x)=x := dite_eq_right h

theorem actual_spin_time_dependent_physical_collar_map_is_continuous
    (C:ActualTopologicalProductCollar X Y) (b:ℝ) (hb:C.lower<b) :
    Continuous (C.actualSpinMoveOnPhysicalCollar b hb) := by
  classical
  let F:=C.actualSpinMoveOnPhysicalCollar b hb
  let O:Set (unitInterval×X):=Prod.snd ⁻¹' (C.U:Set X)
  have op:IsOpen O:=C.U.isOpen.preimage continuous_snd
  have inside:ContinuousOn F O:=by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let z:=fun v:O=>C.coordinates (⟨v.val.2,v.property⟩:C.U)
    have zz:Continuous z:=C.coordinates.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have tm:Continuous (fun v:O=>v.val.1.val):=continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have s0:Continuous (fun v:O=>(z v).2.val):=continuous_subtype_val.comp (continuous_snd.comp zz)
    have mi:Continuous (fun v:O=>min (z v).2.val b):=s0.min continuous_const
    have ht:Continuous (fun v:O=>actualSpinCollarHeightDuringRetraction (z v).2.val b v.val.1) :=
      mi.add ((continuous_const.sub tm).mul (s0.sub mi))
    have chart:Continuous (fun v:O=>C.actualSpinMovingCollarCoordinates b hb v.val.1 (z v)) :=
      (continuous_fst.comp zz).prodMk (ht.subtype_mk _)
    have res:=continuous_subtype_val.comp (C.coordinates.symm.continuous.comp chart)
    apply res.congr
    intro v
    change _=C.actualSpinMoveOnPhysicalCollar b hb v.val
    unfold actualSpinMoveOnPhysicalCollar
    rw [dite_eq_left (show v.val.2∈C.U from v.property)]
    rfl
  apply continuous_iff_continuousAt.mpr
  intro v
  by_cases hx:v.2∈C.U
  · exact (inside v hx).continuousAt (op.mem_nhds hx)
  · let T: Set X:={x|∃h:x∈C.U,b≤(C.coordinates ⟨x,h⟩).2.val}
    have nc:v.2∈Tᶜ:=fun ⟨h,_⟩=>hx h
    have nbh:∀ᶠ u:unitInterval×X in 𝓝 v,u.2∈Tᶜ:=continuous_snd.continuousAt.eventually
      ((C.closedTail b hb).isOpen_compl.eventually_mem nc)
    have eq:F=ᶠ[𝓝 v]Prod.snd:=nbh.mono fun u hu=>by
      by_cases h:u.2∈C.U
      · have low:(C.coordinates ⟨u.2,h⟩).2.val≤b:=le_of_not_ge fun k=>hu ⟨h,k⟩
        have fixed:C.actualSpinMovingCollarCoordinates b hb u.1 (C.coordinates ⟨u.2,h⟩)=C.coordinates ⟨u.2,h⟩:=by
          apply Prod.ext <;> first | rfl | apply Subtype.ext
          simp [actualSpinMovingCollarCoordinates,actualSpinCollarHeightDuringRetraction,min_eq_left low]
        change C.actualSpinMoveOnPhysicalCollar b hb u=u.2
        unfold actualSpinMoveOnPhysicalCollar;rw [dite_eq_left h,fixed,C.coordinates.symm_apply_apply]
      · exact dite_eq_right h
    exact continuous_snd.continuousAt.congr eq.symm

theorem actual_spin_original_collar_deforms_to_its_true_cross_section_preserving_the_clipped_point
    (C:ActualTopologicalProductCollar X Y) (b:ℝ) (hb:C.lower<b) :
    let R:C(X,X):=⟨C.clampToCore b hb,C.actual_collar_clamp_continuous b hb⟩
    ∃F:(ContinuousMap.id X).Homotopy R,(∀t x,F (t,x)=C.actualSpinMoveOnPhysicalCollar b hb (t,x)) ∧ ∀t x,R (F (t,x))=R x := by
  classical
  intro R
  let F:(ContinuousMap.id X).Homotopy R:={
    toFun:=C.actualSpinMoveOnPhysicalCollar b hb
    continuous_toFun:=C.actual_spin_time_dependent_physical_collar_map_is_continuous b hb
    map_zero_left:=by
      intro x;by_cases h:x∈C.U
      · change C.actualSpinMoveOnPhysicalCollar b hb (0,x)=x
        unfold actualSpinMoveOnPhysicalCollar;rw [dite_eq_left h]
        have e:C.actualSpinMovingCollarCoordinates b hb 0 (C.coordinates ⟨x,h⟩)=C.coordinates ⟨x,h⟩:=by
          apply Prod.ext <;> first | rfl | apply Subtype.ext;change min _ b+(1-(0:unitInterval).val)*(_-min _ b)=_
          change min _ b+(1-(0:ℝ))*(_-min _ b)=_;ring
        rw [e,C.coordinates.symm_apply_apply]
      · exact dite_eq_right h
    map_one_left:=by
      intro x;by_cases h:x∈C.U
      · change C.actualSpinMoveOnPhysicalCollar b hb (1,x)=C.clampToCore b hb x
        unfold actualSpinMoveOnPhysicalCollar;rw [dite_eq_left h,C.clamp_formula_inside b hb x h]
        have e (p:Y×Ioi C.lower) : C.actualSpinMovingCollarCoordinates b hb 1 p=C.collarClampCoordinates b hb p:=by
          apply Prod.ext <;> first | rfl | apply Subtype.ext;change min p.2.val b+(1-(1:ℝ))*(p.2.val-min p.2.val b)=min p.2.val b;ring
        rw [e]
      · exact (dite_eq_right h).trans (C.clamp_outside_collar_is_identity b hb h).symm}
  refine ⟨F,fun _ _=>rfl,?_⟩
  intro t x
  by_cases h:x∈C.U
  · let z:=C.coordinates (⟨x,h⟩:C.U)
    let v:=C.coordinates.symm (C.actualSpinMovingCollarCoordinates b hb t z)
    have mv:F (t,x)=v.val:=dite_eq_left h
    change C.clampToCore b hb (F (t,x))=C.clampToCore b hb x
    rw [mv,C.clamp_formula_inside b hb v.val v.property,C.clamp_formula_inside b hb x h]
    have inter:C.collarClampCoordinates b hb (C.actualSpinMovingCollarCoordinates b hb t z)=C.collarClampCoordinates b hb z:=by
      apply Prod.ext <;> first | rfl | apply Subtype.ext
      exact (actual_spin_collar_interpolation_keeps_its_real_clipped_height _ _ _).2
    change (C.coordinates.symm (C.collarClampCoordinates b hb (C.coordinates (C.coordinates.symm _)))).val=_
    rw [C.coordinates.apply_symm_apply,inter]
  · have e:F (t,x)=x:=dite_eq_right h
    rw [e]

#print axioms actual_spin_time_dependent_physical_collar_map_is_continuous
#print axioms actual_spin_original_collar_deforms_to_its_true_cross_section_preserving_the_clipped_point
end
end EMClassification.Tod3.SpinObstruction.ActualTopologicalProductCollar