import C30RSeatSpin.OriginalPhysicalBothActualHalfDisksAreRealDisksWithTheSameCompleteDiameterAndExactRimR3
import C30RSeatSpin.OriginalPhysicalAnyTwoProperActualCircleArcsCanMatchTheirVerySameClosedIntervalParameterWithoutMovingTheirMarksR2

/-! Put the chosen original disk into a reference half-disk, preserving
every marked point of its genuine common rim interval. The non-seam
boundary then reads as the true model semicircle. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

def actualNativeDiskRimInCarrier
    {X : Type*} [TopologicalSpace X] {P : Set X} (E : ActualAngularClosedDisk≃ₜ P) : Set X :=
  range (fun z : ActualAngularDiskRim=>(E (native_actual_rim_in_disk z)).val)

theorem actualOriginalDiskRim_mem_iff
    {X : Type*} [TopologicalSpace X] {P : Set X} (E : ActualAngularClosedDisk≃ₜ P)
    (z : ActualAngularClosedDisk) :
    (E z).val∈actualNativeDiskRimInCarrier E↔z.val∈ActualAngularDiskRim := by
  constructor
  · rintro ⟨s,eq⟩
    have h : native_actual_rim_in_disk s=z := E.injective (Subtype.ext eq)
    have p : s.val=z.val := congrArg Subtype.val h
    exact p ▸ s.property
  · intro h
    let s : ActualAngularDiskRim := ⟨z.val,h⟩
    exact ⟨s,congrArg (fun x : ActualAngularClosedDisk=>(E x).val) (Subtype.ext rfl)⟩

theorem the_given_actual_disk_can_put_its_proper_true_rim_arc_on_the_marked_diameter_exactly
    {X : Type*} [TopologicalSpace X] {P : Set X}
    (E : ActualAngularClosedDisk≃ₜ P) {s : ℝ} (hs : s=1∨s= -1)
    (arc : actualNativeAngularDiameter→P) (ac : Continuous arc) (ai : Injective arc)
    (onRim : ∀t,(E.symm (arc t)).val∈ActualAngularDiskRim)
    (proper : ∃r : ActualAngularDiskRim,∀t,(E (native_actual_rim_in_disk r)).val≠(arc t).val) :
    ∃ J : actualSignedNativeAngularHalfDisk s≃ₜ P,
      (∀t,J (actualHalfDiskMarkedDiameter s t)=arc t) ∧
      ∀ z,(J z).val∈actualNativeDiskRimInCarrier E↔z.val∈ActualAngularDiskRim∨z.val.im=0 := by
  obtain ⟨B,rim⟩ := each_actual_half_disk_has_its_own_true_round_disk_marking_preserving_the_semicircle_and_complete_diameter hs
  let I := actualNativeAngularDiameter
  let d := actualHalfDiskMarkedDiameter s
  have dc : Continuous d := by
    apply Continuous.subtype_mk
    change Continuous (fun t : I=>(t.val:ℂ))
    fun_prop
  have di : Injective d := by
    intro x y h
    apply Subtype.ext
    have eq : (x.val:ℂ)=(y.val:ℂ) := congrArg Subtype.val h
    exact Complex.ofReal_injective eq
  have marked (t : I) : (B.symm (d t)).val∈ActualAngularDiskRim := by
    apply (rim (B.symm (d t))).2
    rw [B.apply_symm_apply]
    exact Or.inr (by change (t.val:ℂ).im=0; simp)
  let U (t : I) : ActualAngularDiskRim := ⟨(B.symm (d t)).val,marked t⟩
  let V (t : I) : ActualAngularDiskRim := ⟨(E.symm (arc t)).val,onRim t⟩
  have Uc : Continuous U :=
    (continuous_subtype_val.comp (B.symm.continuous.comp dc)).subtype_mk _
  have Vc : Continuous V :=
    (continuous_subtype_val.comp (E.symm.continuous.comp ac)).subtype_mk _
  have Ui : Injective U := fun a b eq=>di (B.symm.injective
    (Subtype.ext (congrArg (fun z : ActualAngularDiskRim=>z.val) eq)))
  have Vi : Injective V := fun a b eq=>ai (E.symm.injective
    (Subtype.ext (congrArg (fun z : ActualAngularDiskRim=>z.val) eq)))
  let p0 : actualSignedNativeAngularHalfDisk s := by
    refine ⟨s•Complex.I,?_,?_⟩
    · change s•Complex.I∈closedBall (0:ℂ) 1
      rw [mem_closedBall,dist_zero_right,norm_smul,Complex.norm_I,mul_one,Real.norm_eq_abs]
      rcases hs with rfl|rfl <;> norm_num
    · change 0≤s*(s•Complex.I).im
      simp only [Complex.smul_im,Complex.I_im,smul_eq_mul,mul_one]
      exact mul_self_nonneg s
  have p0rim : p0.val∈ActualAngularDiskRim := by
    change s•Complex.I∈sphere (0:ℂ) 1
    rw [mem_sphere,dist_zero_right,norm_smul,Complex.norm_I,mul_one,Real.norm_eq_abs]
    rcases hs with rfl|rfl <;> norm_num
  let p : ActualAngularDiskRim := ⟨(B.symm p0).val,(rim (B.symm p0)).2 (by
    rw [B.apply_symm_apply]
    exact Or.inl p0rim)⟩
  have offU : p∉range U := by
    rintro ⟨t,eq⟩
    have symread : B.symm (d t)=B.symm p0 :=
      Subtype.ext (congrArg (fun z : ActualAngularDiskRim=>z.val) eq)
    have q := congrArg (fun z : actualSignedNativeAngularHalfDisk s=>z.val.im) (B.symm.injective symread)
    change ((t.val:ℂ)).im=(s•Complex.I).im at q
    simp only [Complex.ofReal_im,Complex.smul_im,Complex.I_im,smul_eq_mul,mul_one] at q
    rcases hs with rfl|rfl <;> norm_num at q
  obtain ⟨k,off⟩ := proper
  have offV : k∉range V := by
    rintro ⟨t,q⟩
    have line : E.symm (arc t)=native_actual_rim_in_disk k :=
      Subtype.ext (congrArg (fun z : ActualAngularDiskRim=>z.val) q)
    exact off t (congrArg Subtype.val ((congrArg E line).symm.trans (E.apply_symm_apply _)))
  obtain ⟨F,_,matchArc⟩ :=
    actual_two_proper_round_rim_arcs_with_one_common_interval_parameter_are_matched_pointwise_by_one_homeomorphism
      (show (-1:ℝ)≤1 by norm_num) U V Uc Vc Ui Vi p k offU offV
  obtain ⟨G,read⟩ := the_same_genuine_circle_homeomorphism_extends_to_the_actual_closed_disk_with_exact_rim_values F
  have Gboundary (z : ActualAngularClosedDisk) : (G z).val∈ActualAngularDiskRim↔z.val∈ActualAngularDiskRim := by
    constructor
    · intro good
      let t : ActualAngularDiskRim := ⟨(G z).val,good⟩
      let a := F.symm t
      have k := read a
      rw [show F a=t from F.apply_symm_apply t] at k
      have same : native_actual_rim_in_disk t=G z := Subtype.ext rfl
      rw [same] at k
      have eq := congrArg (fun d : ActualAngularClosedDisk=>d.val) (G.injective k)
      exact eq ▸ a.property
    · intro good
      let t : ActualAngularDiskRim := ⟨z.val,good⟩
      have eq : native_actual_rim_in_disk t=z := Subtype.ext rfl
      have h := read t
      rw [eq] at h
      exact (congrArg (fun d : ActualAngularClosedDisk=>d.val) h).symm ▸ (F t).property
  let J := B.symm.trans (G.trans E)
  refine ⟨J,?_ ,?_⟩
  · intro t
    change E (G (B.symm (d t)))=arc t
    have before : native_actual_rim_in_disk (U t)=B.symm (d t) := Subtype.ext rfl
    have after : native_actual_rim_in_disk (V t)=E.symm (arc t) := Subtype.ext rfl
    have gg := read (U t)
    rw [matchArc t,before,after] at gg
    rw [gg,E.apply_symm_apply]
  · intro z
    change (E (G (B.symm z))).val∈actualNativeDiskRimInCarrier E↔_
    rw [actualOriginalDiskRim_mem_iff,Gboundary,rim,B.apply_symm_apply]

#print axioms the_given_actual_disk_can_put_its_proper_true_rim_arc_on_the_marked_diameter_exactly
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
