import C30RSeatSpin.ActualTetrahedralCaps
import integration_tod3.SpinActualTheTrueSphericalTailIsThePunctureInItsOwnFilledCartesianChart

/-! The genuine cut is at original collar height b+1, not an abstract
choice of a boundary equivalence. The unit cap sphere maps back to the
very same old angular event, and the two pieces meet exactly in those
events. No central triangulation or spin structure is an assumption. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Metric Topology SpinClifford Tod4
open scoped Topology
noncomputable section
variable {X I:Type*} [TopologicalSpace X]

def nativeCutPoint (C:ActualTopologicalProductCollar X ActualEndUnitSphere)
    (b:ℝ) (hb:C.lower<b) (u:Angle) : C.U :=
  C.coordinates.symm (u,⟨b+1,hb.trans (lt_add_of_pos_right _ zero_lt_one)⟩)

theorem nativeCutPoint_read (C:ActualTopologicalProductCollar X ActualEndUnitSphere)
    (b:ℝ) (hb:C.lower<b) (u:Angle) :
    (C.coordinates (nativeCutPoint C b hb u)).1=u ∧
      (C.coordinates (nativeCutPoint C b hb u)).2.val=b+1 := by
  unfold nativeCutPoint
  simp only [Homeomorph.apply_symm_apply,and_self]

variable (C:I→ActualTopologicalProductCollar X ActualEndUnitSphere) (b:I→ℝ)
    (hb:∀i,(C i).lower<b i) (sep:Pairwise (fun i j=>Disjoint ((C i).U:Set X) ((C j).U:Set X)))

theorem native_unit_cap_is_the_original_cut_event (i:I) (u:Angle) :
    let D:=actualSpinPhysicallyFilledSphericalEnds C b hb sep
    D.cap i u.val=D.old (nativeCutPoint (C i) (b i) (hb i) u).val := by
  intro D
  let v:=nativeCutPoint (C i) (b i) (hb i) u
  have v0 := nativeCutPoint_read (C i) (b i) (hb i) u
  have r0 : b i < ((C i).coordinates v).2.val := by rw [v0.2]; exact lt_add_of_pos_right _ zero_lt_one
  have deep : v.val∈(actualSpinTrueOpenTailAbovePhysicalHeight (C i) (b i):Set X) :=
    (actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate (C i) (b i) v.val).2 ⟨v.property,r0⟩
  let z: D.tails i := ⟨v.val,deep⟩
  have rr := actual_spin_the_same_filled_Cartesian_chart_reads_the_original_angle_and_reciprocal_height
    (C i) (b i) (hb i) z
  have read := actual_spin_the_genuine_deep_tail_coordinate_identifies_the_original_angular_point_and_unmodified_height
    (C i) (b i) (hb i) z v.property
  have polar : (D.polar i z).val=u.val := by
    change (actualSpinTheSameEndInvertedPolar (C i) (b i) (hb i) z).val=_
    rw [rr.1,read.2,read.1]
    change (1 / (((C i).coordinates v).2.val - b i)) • (((C i).coordinates v).1.val) = u.val
    rw [v0.2,v0.1,add_sub_cancel_left,div_one,one_smul]
  rw [←polar,D.cap_on_actual_end]

variable [Fintype I]

include sep in
theorem native_marked_sphere_is_in_cut_core (i:I) (u:Angle) :
    (nativeCutPoint (C i) (b i) (hb i) u).val∈
      actualCollarTruncationCore C (fun k=>b k+1) Finset.univ := by
  classical
  let v:=nativeCutPoint (C i) (b i) (hb i) u
  intro j _ vj
  by_cases e:j=i
  · subst j
    change ((C i).coordinates v).2.val≤b i+1
    exact (nativeCutPoint_read (C i) (b i) (hb i) u).2.le
  · exact ((Set.disjoint_left.mp (sep (Ne.symm e))) v.property vj).elim

theorem native_truncation_and_its_actual_cap_meet_exactly_on_its_own_angular_sphere (i:I):
    let D:=actualSpinPhysicallyFilledSphericalEnds C b hb sep
    let K:=actualCollarTruncationCore C (fun k=>b k+1) Finset.univ
    D.old '' K ∩ D.cap i '' closedBall 0 1 =
      range (fun u:Angle=>D.old (nativeCutPoint (C i) (b i) (hb i) u).val) := by
  intro D K
  ext z
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,cap⟩
    have tail:=actual_spin_a_small_closed_cap_radius_reads_an_actual_cofinal_closed_end_of_the_same_physical_orbit
      C b hb sep i (b i+1) (lt_add_of_pos_right _ zero_lt_one)
    change D.old ⁻¹' (D.cap i '' closedBall (0:SpaceModel) (1/(b i+1-b i)))=_ at tail
    rw [add_sub_cancel_left,div_one] at tail
    have inc : x∈D.old ⁻¹' (D.cap i '' closedBall 0 1):=cap
    rw [tail] at inc
    obtain ⟨u,hlo⟩:=inc
    let v:(C i).U:=⟨x,u⟩
    have hhi:((C i).coordinates v).2.val≤b i+1:=hx i (Finset.mem_univ i) u
    have h0 : ((C i).coordinates v).2.val=b i+1:=le_antisymm hhi hlo
    let a:=((C i).coordinates v).1
    have eq:nativeCutPoint (C i) (b i) (hb i) a=v:=by
      apply (C i).coordinates.injective
      unfold nativeCutPoint
      rw [Homeomorph.apply_symm_apply]
      apply Prod.ext
      · rfl
      · exact Subtype.ext h0.symm
    exact ⟨a,congrArg D.old (congrArg Subtype.val eq)⟩
  · rintro ⟨u,rfl⟩
    refine ⟨⟨_,native_marked_sphere_is_in_cut_core C b hb sep i u,rfl⟩,u.val,?_,
      native_unit_cap_is_the_original_cut_event C b hb sep i u⟩
    rw [Metric.mem_closedBall,dist_zero_right,angle_unit]

#print axioms native_unit_cap_is_the_original_cut_event
#print axioms native_truncation_and_its_actual_cap_meet_exactly_on_its_own_angular_sphere
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin