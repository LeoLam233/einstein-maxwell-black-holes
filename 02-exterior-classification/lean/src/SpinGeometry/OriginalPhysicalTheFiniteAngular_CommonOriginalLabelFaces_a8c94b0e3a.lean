import C30RSeatSpin.OriginalPhysicalTheSameNativeAngularSkeletonHasItsCoherentFiniteBarycentricCoordinatesWithOneMidpointPerPhysicalEdgeR3
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Set.Finite.Powerset

/-! The same finite labelled coordinates have genuine standard simplices:
a point lies in a written face exactly when all its weights are
nonnegative, sum to one, and vanish off that face. In particular two
geometric simplices meet only on the simplex of their common labels. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set
open scoped BigOperators
noncomputable section
set_option autoImplicit false

def actualNativeAngularCoordinateSimplex {I : Type*} (s : Set I) : Set (I→ℝ) :=
  convexHull ℝ (actualNativeWireCoordinateUnit '' s)

theorem the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support
    {I : Type*} [Fintype I] (s : Set I) :
    actualNativeAngularCoordinateSimplex s=
      {a : I→ℝ | (∀i,0≤a i) ∧ (∑ i,a i)=1 ∧ ∀ i∉s,a i=0} := by
  classical
  let P := {a : I→ℝ | (∀i,0≤a i) ∧ (∑ i,a i)=1 ∧ ∀ i∉s,a i=0}
  change convexHull ℝ (actualNativeWireCoordinateUnit '' s) = P
  have pc : Convex ℝ P := by
    intro u hu v hv a b ha hb hsum
    change (∀i,0≤(a • u+b • v) i) ∧ (∑ i,(a • u+b • v) i)=1 ∧
      ∀ i∉s,(a • u+b • v) i=0
    have ru : ∀i,(a • u+b • v) i=a*u i+b*v i := by intro i; rfl
    refine ⟨fun i=>by rw [ru]; exact add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)),
      ?_,?_⟩
    · simp_rw [ru]
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hu.2.1,hv.2.1,mul_one,mul_one]
      exact hsum
    · intro i hi
      rw [ru,hu.2.2 i hi,hv.2.2 i hi,mul_zero,mul_zero,add_zero]
  have supported : actualNativeWireCoordinateUnit '' s⊆P := by
    rintro a ⟨i,hi,rfl⟩
    refine ⟨fun j=>by unfold actualNativeWireCoordinateUnit; split_ifs <;> norm_num,?_ ,?_⟩
    · rw [Finset.sum_eq_single i]
      · exact actualNativeWireCoordinateUnit_self i
      · intro j _ outside
        exact actualNativeWireCoordinateUnit_of_ne outside
      · simp
    · intro j outside
      exact actualNativeWireCoordinateUnit_of_ne (fun h=>outside (h.symm ▸ hi))
  refine le_antisymm (convexHull_min supported pc) ?_
  intro x hx
  let t := (Set.toFinite s).toFinset
  have tRead (j : I) : j∈t↔j∈s := Set.Finite.mem_toFinset _
  have sumx : ∑ i∈t,x i=1 := by
    rw [←hx.2.1]
    exact Finset.sum_subset (Finset.subset_univ _) (fun j _ outside=>hx.2.2 j (fun z=>outside ((tRead j).2 z)))
  have actual : ∑ i∈t,x i • actualNativeWireCoordinateUnit i=x := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hj : j∈t
    · rw [Finset.sum_eq_single j]
      · rw [actualNativeWireCoordinateUnit_self,mul_one]
      · intro i _ different
        rw [actualNativeWireCoordinateUnit_of_ne different.symm,mul_zero]
      · exact fun h=>(h hj).elim
    · rw [hx.2.2 j (fun z=>hj ((tRead j).2 z))]
      apply Finset.sum_eq_zero
      intro i hi
      rw [actualNativeWireCoordinateUnit_of_ne (show j≠i from fun e=>hj (e.symm ▸ hi)),mul_zero]
  have inHull : (∑ i∈t,x i • actualNativeWireCoordinateUnit i)∈
      convexHull ℝ (actualNativeWireCoordinateUnit '' s) :=
    (convex_convexHull ℝ (actualNativeWireCoordinateUnit '' s)).sum_mem (fun i _=>hx.1 i) sumx
      (fun i hi=>subset_convexHull ℝ _ ⟨i,(tRead i).1 hi,rfl⟩)
  rwa [actual] at inHull

theorem two_original_angular_simplices_intersect_exactly_on_the_simplex_of_their_shared_physical_labels
    {I : Type*} [Fintype I] (s t : Set I) :
    actualNativeAngularCoordinateSimplex s ∩ actualNativeAngularCoordinateSimplex t=
      actualNativeAngularCoordinateSimplex (s∩t) := by
  classical
  simp only [the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support]
  ext a
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h.1,h.2.1,?_⟩
    intro j outside
    by_cases js : j∈s
    · exact k.2.2 j (fun jt=>outside ⟨js,jt⟩)
    · exact h.2.2 j js
  · intro h
    exact ⟨⟨h.1,h.2.1,fun j outside=>h.2.2 j (fun m=>outside m.1)⟩,
      ⟨h.1,h.2.1,fun j outside=>h.2.2 j (fun m=>outside m.2)⟩⟩

theorem an_original_named_unit_vertex_is_in_its_written_coordinate_simplex_exactly_for_its_own_real_label
    {I : Type*} [Fintype I] (s : Set I) (i : I) :
    actualNativeWireCoordinateUnit i∈actualNativeAngularCoordinateSimplex s↔i∈s := by
  constructor
  · intro h
    rw [the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support] at h
    by_contra outside
    exact one_ne_zero ((actualNativeWireCoordinateUnit_self i).symm.trans (h.2.2 i outside))
  · exact fun hi=>subset_convexHull ℝ _ ⟨i,hi,rfl⟩

#print axioms the_standard_same_label_angular_simplex_has_exactly_its_nonnegative_unit_weights_and_its_written_support
#print axioms two_original_angular_simplices_intersect_exactly_on_the_simplex_of_their_shared_physical_labels
#print axioms an_original_named_unit_vertex_is_in_its_written_coordinate_simplex_exactly_for_its_own_real_label
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
