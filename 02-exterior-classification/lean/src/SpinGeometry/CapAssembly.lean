import C30RSeatSpin.OriginalCapSeam
import integration_tod3.SpinActualTheTrueClosedTailPropertyMakesTheSameFiniteSphericalFillingHausdorffWithNativeCharts

/-! The actual compact truncated old section and all the eight-tetrahedron
cones present the original filled manifold as a topological quotient. Its
fibres are computed, so the identifications required of a future marking
of the central compact core are precisely the named original boundary
events, not a hypothesis that a global homeomorphism already exists. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Metric Topology SpinClifford Tod4
open scoped Topology
noncomputable section

abbrev OctCap := actualSpinBarycentricUnderlying (coneCells actualSpinOctahedralComplex)
def actualBallToTetrahedra : CapBall ≃ₜ OctCap :=
  solidHomeomorph actualSpinTheOctahedronHomeomorphismOfTheSamePhysicalAngularSphere
    ⟨endUnitAxis 0,by simpa only [Metric.mem_sphere,dist_zero_right] using Recovery.actual_recovery_end_axis_norm 0⟩

def unitBallMark (u:Angle) : CapBall := ⟨u.val,by simp [Metric.mem_closedBall,dist_zero_right]⟩
def octBoundaryMark (u:Angle) : OctCap := actualBallToTetrahedra (unitBallMark u)

variable {X I:Type*} [TopologicalSpace X] [Fintype I]
variable (C:I→ActualTopologicalProductCollar X ActualEndUnitSphere) (b:I→ℝ)
    (hb:∀i,(C i).lower<b i) (sep:Pairwise (fun i j=>Disjoint ((C i).U:Set X) ((C j).U:Set X)))

abbrev physicalCutCore := actualCollarTruncationCore C (fun i=>b i+1) Finset.univ
abbrev coreAndEightTetrahedra := (physicalCutCore C b) ⊕ (Σ _:I,OctCap)

def pieceMap : coreAndEightTetrahedra C b → (actualSpinPhysicallyFilledSphericalEnds C b hb sep).Carrier
  | Sum.inl x => (actualSpinPhysicallyFilledSphericalEnds C b hb sep).old x.val
  | Sum.inr ⟨i,w⟩=> (actualSpinPhysicallyFilledSphericalEnds C b hb sep).cap i (actualBallToTetrahedra.symm w).val

theorem core_and_each_tetrahedral_ball_meet_only_on_the_prescribed_angle
    (x:physicalCutCore C b) (i:I) (w:OctCap) :
    pieceMap C b hb sep (.inl x)=pieceMap C b hb sep (.inr ⟨i,w⟩) ↔
      ∃u:Angle, x.val=(nativeCutPoint (C i) (b i) (hb i) u).val ∧ w=octBoundaryMark u := by
  let D:=actualSpinPhysicallyFilledSphericalEnds C b hb sep
  let T:=actualBallToTetrahedra
  change D.old x.val=D.cap i (T.symm w).val ↔ _
  constructor
  · intro eq
    have member : D.old x.val∈ D.old '' physicalCutCore C b ∩ D.cap i '' closedBall 0 1 :=
      ⟨⟨x.val,x.property,rfl⟩,⟨_,(T.symm w).property,eq.symm⟩⟩
    rw [native_truncation_and_its_actual_cap_meet_exactly_on_its_own_angular_sphere C b hb sep i] at member
    obtain ⟨u,h⟩:=member
    have same : x.val=(nativeCutPoint (C i) (b i) (hb i) u).val := (D.old_injective h).symm
    refine ⟨u,same,?_⟩
    have ew : (T.symm w).val = u.val := D.cap_injective i
      (eq.symm.trans (h.symm.trans (native_unit_cap_is_the_original_cut_event C b hb sep i u).symm))
    have pair : T.symm w=unitBallMark u := Subtype.ext ew
    change w=T (unitBallMark u)
    rw [←pair,T.apply_symm_apply]
  · rintro ⟨u,same,rfl⟩
    change D.old x.val=D.cap i (T.symm (T (unitBallMark u))).val
    rw [T.symm_apply_apply,same]
    exact (native_unit_cap_is_the_original_cut_event C b hb sep i u).symm

theorem different_physical_caps_never_identify_distinct_points (i j:I) (w v:OctCap):
    pieceMap C b hb sep (.inr ⟨i,w⟩)=pieceMap C b hb sep (.inr ⟨j,v⟩) ↔ i=j ∧ w=v := by
  let D:=actualSpinPhysicallyFilledSphericalEnds C b hb sep
  change D.cap i _=D.cap j _ ↔ _
  constructor
  · intro eq
    have ij : i=j := by
      by_contra no
      exact Set.disjoint_left.mp (D.distinct_caps_disjoint no) (Set.mem_range_self _) ⟨_,eq.symm⟩
    subst j
    exact ⟨rfl,actualBallToTetrahedra.symm.injective (Subtype.ext (D.cap_injective i eq))⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem physical_join_covers_the_whole_actual_filling :
    Surjective (pieceMap C b hb sep) := by
  classical
  let D:=actualSpinPhysicallyFilledSphericalEnds C b hb sep
  intro z
  cases z with
  | inl x =>
    by_cases k:x∈physicalCutCore C b
    · exact ⟨.inl ⟨x,k⟩,rfl⟩
    · have tail : ∃i,∃u:x∈((C i).U:Set X),b i+1≤((C i).coordinates ⟨x,u⟩).2.val := by
        by_contra! no
        apply k
        intro i _ u
        exact (no i u).le
      obtain ⟨i,u,hi⟩:=tail
      have eq:=actual_spin_a_small_closed_cap_radius_reads_an_actual_cofinal_closed_end_of_the_same_physical_orbit
        C b hb sep i (b i+1) (lt_add_of_pos_right _ zero_lt_one)
      change D.old ⁻¹' (D.cap i '' closedBall (0:SpaceModel) (1/(b i+1-b i)))=_ at eq
      rw [add_sub_cancel_left,div_one] at eq
      have inCap : x∈D.old ⁻¹' (D.cap i '' closedBall (0:SpaceModel) 1) := by rw [eq];exact ⟨u,hi⟩
      obtain ⟨v,ball,ev⟩:=inCap
      let a:CapBall:=⟨v,ball⟩
      refine ⟨.inr ⟨i,actualBallToTetrahedra a⟩,?_⟩
      change D.cap i (actualBallToTetrahedra.symm (actualBallToTetrahedra a)).val=D.old x
      rw [Homeomorph.symm_apply_apply]
      exact ev
  | inr i =>
    let o:CapBall:=⟨0,by simp⟩
    refine ⟨.inr ⟨i,actualBallToTetrahedra o⟩,?_⟩
    change D.cap i (actualBallToTetrahedra.symm (actualBallToTetrahedra o)).val=D.added i
    rw [Homeomorph.symm_apply_apply]
    exact D.cap_center i

theorem actual_core_and_all_eight_tetrahedral_caps_present_the_same_filled_space
    [T2Space X] (compact:IsCompact (physicalCutCore C b)) :
    IsQuotientMap (pieceMap C b hb sep) ∧
    (∀x y:physicalCutCore C b, pieceMap C b hb sep (.inl x)=pieceMap C b hb sep (.inl y) ↔ x=y) ∧
    (∀i j w v,pieceMap C b hb sep (.inr ⟨i,w⟩)=pieceMap C b hb sep (.inr ⟨j,v⟩) ↔ i=j ∧ w=v) ∧
    (∀x i w,pieceMap C b hb sep (.inl x)=pieceMap C b hb sep (.inr ⟨i,w⟩) ↔
      ∃u:Angle,x.val=(nativeCutPoint (C i) (b i) (hb i) u).val ∧ w=octBoundaryMark u) := by
  let D:=actualSpinPhysicallyFilledSphericalEnds C b hb sep
  letI : T2Space D.Carrier:=actual_spin_the_old_spherical_ends_make_their_own_filled_physical_orbit_hausdorff C b hb sep
  letI : CompactSpace (physicalCutCore C b):=isCompact_iff_compactSpace.mp compact
  letI : CompactSpace CapBall:=isCompact_iff_compactSpace.mp (isCompact_closedBall (0:SpaceModel) 1)
  letI : CompactSpace OctCap:=actualBallToTetrahedra.compactSpace
  have cont:Continuous (pieceMap C b hb sep) := continuous_sum_dom.mpr
    ⟨D.old_continuous.comp continuous_subtype_val,
      continuous_sigma (fun i=>(D.cap_continuous i).comp (continuous_subtype_val.comp actualBallToTetrahedra.symm.continuous))⟩
  refine ⟨IsQuotientMap.of_surjective_continuous (physical_join_covers_the_whole_actual_filling C b hb sep) cont,
    ?_,different_physical_caps_never_identify_distinct_points C b hb sep,
    core_and_each_tetrahedral_ball_meet_only_on_the_prescribed_angle C b hb sep⟩
  intro x y
  exact ⟨fun eq=>Subtype.ext (D.old_injective eq),fun eq=>eq ▸ rfl⟩

#print axioms core_and_each_tetrahedral_ball_meet_only_on_the_prescribed_angle
#print axioms actual_core_and_all_eight_tetrahedral_caps_present_the_same_filled_space
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin