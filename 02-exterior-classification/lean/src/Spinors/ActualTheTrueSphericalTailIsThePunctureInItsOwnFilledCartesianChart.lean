import integration_tod3.SpinActualFillingTheActualDisjointEndCollarsAddsOnlyTheirOwnMarkedCentersAndLeavesTheOriginalOrbitOpen
import integration_tod3.SpinActualEachOriginalCollarHasItsOwnSmoothlyMarkedDeepCylinderAndTheCoreProjectionKeepsItsActualAngularPoint
import integration_tod3.SpinActualOriginalSphericalCollarUsesOneNativeAnnularSpatialChart
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-! One cofinal physical collar coordinate, not an auxiliary sphere,
pays a genuine filling chart. The new point is radius zero; the same
old angular variable is retained, and the radius is 1/(height-cut).
Thus cap neighborhoods are exactly the old cofinal end neighborhoods.
The physical metric is kept on the original open exterior throughout. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Metric Topology SpinClifford Tod4
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7400000

def actualSpinPositiveCapReciprocal : Ioi (0:ℝ) ≃ₜ Ioi (0:ℝ) where
  toFun := fun r=>⟨1/r.val,by change 0<1/r.val; exact one_div_pos.mpr (show 0<r.val from r.property)⟩
  invFun := fun r=>⟨1/r.val,by change 0<1/r.val; exact one_div_pos.mpr (show 0<r.val from r.property)⟩
  left_inv := by
    intro r
    apply Subtype.ext
    change 1/(1/r.val)=r.val
    simp only [one_div,inv_inv]
  right_inv := by
    intro r
    apply Subtype.ext
    change 1/(1/r.val)=r.val
    simp only [one_div,inv_inv]
  continuous_toFun :=
    (continuous_const.div continuous_subtype_val (fun r=>r.property.ne')).subtype_mk (fun r=>by change 0<1/r.val; exact one_div_pos.mpr (show 0<r.val from r.property))
  continuous_invFun :=
    (continuous_const.div continuous_subtype_val (fun r=>r.property.ne')).subtype_mk (fun r=>by change 0<1/r.val; exact one_div_pos.mpr (show 0<r.val from r.property))

variable {X I : Type*} [TopologicalSpace X]

def actualSpinTheSameEndInvertedPolar (C : ActualTopologicalProductCollar X ActualEndUnitSphere)
    (b : ℝ) (hb : C.lower<b) :
    (actualSpinTrueOpenTailAbovePhysicalHeight C b) ≃ₜ ({0}ᶜ : Set SpaceModel) :=
  (actualSpinTrueDeepTailOriginalCoordinates C b hb).trans
      (((Homeomorph.refl ActualEndUnitSphere).prodCongr
        ((actualSpinStrictEndHeightRadius b).trans actualSpinPositiveCapReciprocal)).trans
        (homeomorphUnitSphereProd SpaceModel).symm)

theorem actual_spin_the_same_filled_Cartesian_chart_reads_the_original_angle_and_reciprocal_height
    (C : ActualTopologicalProductCollar X ActualEndUnitSphere) (b : ℝ) (hb : C.lower<b)
    (x : actualSpinTrueOpenTailAbovePhysicalHeight C b) :
    let w := actualSpinTrueDeepTailOriginalCoordinates C b hb x
    let v := (actualSpinTheSameEndInvertedPolar C b hb x).val
    v=(1/(w.2.val-b)) • w.1.val ∧ ‖v‖=1/(w.2.val-b) := by
  intro w v
  have vz : v=(1/(w.2.val-b)) • w.1.val := rfl
  have hp : 0<w.2.val-b := sub_pos.mpr w.2.property
  have un : ‖w.1.val‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using w.1.property
  exact ⟨vz,by rw [vz,norm_smul,Real.norm_of_nonneg (one_div_pos.mpr hp).le,un,mul_one]⟩

def actualSpinPhysicallyFilledSphericalEnds (C : I→ActualTopologicalProductCollar X ActualEndUnitSphere)
    (b : I→ℝ) (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) :
    ActualSpinOriginalEndFilling X I SpaceModel where
  point := 0
  tails := fun i=>actualSpinTrueOpenTailAbovePhysicalHeight (C i) (b i)
  polar := fun i=>actualSpinTheSameEndInvertedPolar (C i) (b i) (hb i)
  disjoint := by
    intro i j hij
    exact (sep hij).mono
      (fun x hx=>((actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate (C i) (b i) x).mp hx).choose)
      (fun x hx=>((actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate (C j) (b j) x).mp hx).choose)

theorem actual_spin_a_small_closed_cap_radius_reads_an_actual_cofinal_closed_end_of_the_same_physical_orbit
    (C : I→ActualTopologicalProductCollar X ActualEndUnitSphere) (b : I→ℝ)
    (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X)))
    (i : I) (s : ℝ) (hs : b i<s) :
    let D := actualSpinPhysicallyFilledSphericalEnds C b hb sep
    D.old ⁻¹' (D.cap i '' closedBall (0:SpaceModel) (1/(s-b i))) =
      {x:X|∃h:x∈((C i).U : Set X),s≤((C i).coordinates ⟨x,h⟩).2.val} := by
  intro D
  ext x
  constructor
  · rintro ⟨v,vh,e⟩
    obtain ⟨y,yx,yv⟩:=(D.cap_eq_old i v x).mp e
    subst x
    let z : actualSpinTrueOpenTailAbovePhysicalHeight (C i) (b i) := y
    obtain ⟨u,_⟩:=(actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate
      (C i) (b i) y.val).mp z.property
    have rt := (actual_spin_the_genuine_deep_tail_coordinate_identifies_the_original_angular_point_and_unmodified_height
      (C i) (b i) (hb i) z u).2
    have nr := (actual_spin_the_same_filled_Cartesian_chart_reads_the_original_angle_and_reciprocal_height
      (C i) (b i) (hb i) z).2
    have n : ‖v‖=1/(((C i).coordinates ⟨y.val,u⟩).2.val-b i) := by
      rw [←yv]
      change ‖(actualSpinTheSameEndInvertedPolar (C i) (b i) (hb i) z).val‖=_
      exact nr.trans (congrArg (fun r:ℝ=>1/(r-b i)) rt)
    have hpos : 0<((C i).coordinates ⟨y.val,u⟩).2.val-b i := by
      rw [←rt]
      exact sub_pos.mpr (actualSpinTrueDeepTailOriginalCoordinates (C i) (b i) (hb i) z).2.property
    have vcap : ‖v‖≤1/(s-b i) := by simpa only [mem_closedBall,dist_zero_right] using vh
    rw [n,div_le_div_iff₀ hpos (sub_pos.mpr hs),one_mul,one_mul] at vcap
    exact ⟨u,by linarith only [vcap]⟩
  · rintro ⟨u,hu⟩
    have hh : x∈(actualSpinTrueOpenTailAbovePhysicalHeight (C i) (b i) : Set X) :=
      (actual_spin_membership_in_the_true_deep_collar_uses_the_actual_radial_coordinate
        (C i) (b i) x).mpr ⟨u,hs.trans_le hu⟩
    let y : D.tails i := ⟨x,hh⟩
    let v := (D.polar i y).val
    have rt := (actual_spin_the_genuine_deep_tail_coordinate_identifies_the_original_angular_point_and_unmodified_height (C i) (b i) (hb i) y u).2
    have nr := (actual_spin_the_same_filled_Cartesian_chart_reads_the_original_angle_and_reciprocal_height (C i) (b i) (hb i) y).2
    have n : ‖v‖=1/(((C i).coordinates ⟨x,u⟩).2.val-b i) :=
      nr.trans (congrArg (fun r:ℝ=>1/(r-b i)) rt)
    refine ⟨v,?_,D.cap_on_actual_end i y⟩
    change dist v 0≤1/(s-b i)
    rw [dist_zero_right,n]
    apply (div_le_div_iff₀ (sub_pos.mpr (hs.trans_le hu)) (sub_pos.mpr hs)).mpr
    linarith only [hu]

theorem actual_spin_the_original_finitely_truncated_core_and_its_own_small_caps_pay_compactness
    [Fintype I] (C : I→ActualTopologicalProductCollar X ActualEndUnitSphere) (b : I→ℝ)
    (hb : ∀i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X)))
    (hc : IsCompact (actualCollarTruncationCore C (fun i=>b i+1) Finset.univ)) :
    CompactSpace (actualSpinPhysicallyFilledSphericalEnds C b hb sep).Carrier := by
  classical
  let D := actualSpinPhysicallyFilledSphericalEnds C b hb sep
  let K := actualCollarTruncationCore C (fun i=>b i+1) Finset.univ
  let B : Set SpaceModel := closedBall 0 1
  have cover : (univ : Set D.Carrier)=D.old '' K ∪ ⋃i,D.cap i '' B := by
    refine subset_antisymm ?_ (subset_univ _)
    intro z _
    cases z with
    | inl x =>
      by_cases h : x∈K
      · exact Or.inl ⟨x,h,rfl⟩
      · apply Or.inr
        have v : ∃i,∃u:x∈((C i).U : Set X), b i+1≤((C i).coordinates ⟨x,u⟩).2.val := by
          by_contra! no
          apply h
          intro i hi u
          exact (no i u).le
        obtain ⟨i,hi,hv⟩:=v
        have e := actual_spin_a_small_closed_cap_radius_reads_an_actual_cofinal_closed_end_of_the_same_physical_orbit
          C b hb sep i (b i+1) (lt_add_of_pos_right _ zero_lt_one)
        have e₁ : 1/(b i+1-b i)=1 := by rw [add_sub_cancel_left,div_one]
        change D.old ⁻¹' (D.cap i '' closedBall (0:SpaceModel) (1/(b i+1-b i))) = _ at e
        rw [e₁] at e
        apply Set.mem_iUnion.mpr
        refine ⟨i,?_⟩
        change x ∈ D.old ⁻¹' (D.cap i '' closedBall (0:SpaceModel) 1)
        rw [e]
        exact ⟨hi,hv⟩
    | inr i =>
      exact Or.inr (Set.mem_iUnion.mpr ⟨i,⟨0,by simp [B],D.cap_center i⟩⟩)
  constructor
  rw [cover]
  exact (hc.image D.old_continuous).union
    (isCompact_iUnion fun i=>(isCompact_closedBall (0:SpaceModel) 1).image (D.cap_continuous i))

#print axioms actual_spin_the_same_filled_Cartesian_chart_reads_the_original_angle_and_reciprocal_height
#print axioms actual_spin_a_small_closed_cap_radius_reads_an_actual_cofinal_closed_end_of_the_same_physical_orbit
#print axioms actual_spin_the_original_finitely_truncated_core_and_its_own_small_caps_pay_compactness
end
end EMClassification.Tod3.SpinObstruction
