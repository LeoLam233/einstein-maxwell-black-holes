import C30RSeatSpin.OriginalPhysicalTheSameOddFiniteGraphSuppliesItsOwnPhysicalCopyIsometryAndNegativeNormalDeterminantR3
import integration_tod3.SpinActualTheRealCompactFaceDoubleIsTheClosedTwoGraphsOfOneOriginalBoundaryDefiningHeight

/-! The finite physical seam of the genuine compact-height double is
the original compact zero boundary embedded in the same two graphs.
Its own finite covering rooms place it in an actual normal
hyperplane, hence it is null at the existing metric volume. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem the_same_actual_filled_compact_seam_supplies_its_own_finite_charts_and_has_zero_original_doubled_volume
    {S : Type*} [TopologicalSpace S] {b : S→ℝ}
    (bc : Continuous b) (bn : ∀x,0≤b x) (compact : IsCompact {x:S|b x=0}) :
    let X := ActualSpinCompactHeightDouble b
    let s := actualSpinSignedCompactHeightDouble b
    let ρ := actualSpinTrueCompactHeightDoubleReflection b
    let Z : Set X := {x|s x=0}
    let U : Set X := {x|0<s x}
    ∀ [MeasurableSpace X] [BorelSpace X] [Nonempty X] [SecondCountableTopology X]
      (A : ActualSpatialMetricAtlas X),
      (∀p : Z,∀x∈(A.chart p.val).source,
        A.chart p.val (ρ x)=actualGraphFaceReflect (A.chart p.val x)) →
      IsCompact Z ∧ A.volume {x|x∉U ∧ ρ x∉U}=0 := by
  classical
  intro X s ρ Z U mX boX nX scX A reflect
  let j := actualSpinOriginalToCompactHeightDouble b bn
  have jc : Continuous j := (continuous_id.prodMk bc).subtype_mk _
  have seam : Z=j '' {x:S|b x=0} := by
    ext x
    constructor
    · intro hx
      let q := actualSpinProjectCompactHeightDouble b x
      have e : |s x|=b q := x.property
      have q0 : b q=0 := by simpa only [show s x=0 from hx,abs_zero] using e.symm
      refine ⟨q,q0,?_⟩
      apply Subtype.ext
      exact Prod.ext rfl (q0.trans (show s x=0 from hx).symm)
    · rintro ⟨q,hq,rfl⟩
      exact hq
  have Zc : IsCompact Z := seam.symm ▸ compact.image jc
  let V (p : Z) := (A.chart p.val).source
  have cover : Z⊆⋃p:Z,V p := by
    intro z h
    exact mem_iUnion.mpr ⟨⟨z,h⟩,A.memSource z⟩
  obtain ⟨F,hF⟩ := Zc.elim_finite_subcover V (fun p=>(A.chart p.val).open_source) cover
  let p (i : {z:Z//z∈F}) : X := i.val.val
  have thisCover : Z⊆⋃i,(A.chart (p i)).source := by
    intro x hx
    obtain ⟨z,hz,xx⟩ := mem_iUnion₂.mp (hF hx)
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,xx⟩
  have written (i : {z:Z//z∈F}) (x:X) (hx:x∈(A.chart (p i)).source) (xz:s x=0) :
      A.chart (p i) x 0=0 := by
    have f : ρ x=x :=
      ((actual_spin_the_real_reflection_swaps_open_sides_and_identifies_exactly_the_original_marked_zero_height b bn x).2.2.2.1).mpr xz
    have a := congrArg (fun y : SpaceModel=>y (0:Ix3)) (reflect i.val x hx)
    change A.chart (p i) (ρ x) 0=actualGraphFaceReflect (A.chart (p i) x) 0 at a
    rw [f,actualGraphFaceReflect_slot] at a
    norm_num [actualGraphFaceSign] at a
    linarith only [a]
  have sc : Continuous s := (actual_spin_the_genuine_compact_face_double_is_closed_and_its_two_exact_projections_are_continuous b bc).2.1
  have null : A.volume Z=0 :=
    the_actual_genuine_finite_seam_is_null_under_its_own_measured_metric_using_only_its_real_regular_normal_charts
      A s sc p thisCover written
  have marked : {x:X|x∉U ∧ ρ x∉U}=Z := by
    ext x
    change (¬0<s x ∧ ¬0< -(s x))↔s x=0
    constructor
    · intro h
      have a := le_of_not_gt h.1
      have d := le_of_not_gt h.2
      linarith only [a,d]
    · intro hx
      simp [hx]
  exact ⟨Zc,by rw [marked,null]⟩

#print axioms the_same_actual_filled_compact_seam_supplies_its_own_finite_charts_and_has_zero_original_doubled_volume
end
end EMClassification.Tod3.SpinEnd
