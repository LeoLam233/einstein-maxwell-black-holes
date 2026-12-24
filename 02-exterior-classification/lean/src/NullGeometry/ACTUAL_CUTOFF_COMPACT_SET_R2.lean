import NULL_AREA_ACTUAL_COMPACT_PARTITION
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))
include H

/-- A positive-support test can be dominated by a single genuine
smooth bump supported in the same open set, with exact [0,1] range. -/
theorem actualSmoothCutoff_onCompact {K O : Set M} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ φ : M → ℝ, ContMDiff STModel 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ O ∧ EqOn φ 1 K ∧ ∀ x, φ x ∈ Icc (0:ℝ) 1 := by
  classical
  let _ : T2Space M := H.hausdorff
  obtain ⟨b,N,hb,hcover⟩ := H.actualFiniteCoverCutoffs hK (fun _ => O)
    (fun _ => hO) (fun p => hKO p.property)
  obtain ⟨w,hw,hSum⟩ := nullArea_partition_from_bumps N b
    (fun j => ⟨(hb j).1,(hb j).2.1,(hb j).2.2.2⟩)
  let φ := fun x => ∑ j ∈ N, w j x
  let C := ⋃ j ∈ N, tsupport (w j)
  have hc (S : Finset K) (hS : S ⊆ N) : IsCompact (⋃ j ∈ S, tsupport (w j)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.set_biUnion_insert]
      exact ((hw i (hS (Finset.mem_insert_self _ _))).2.1).union
        (ih (fun j hj => hS (Finset.mem_insert_of_mem hj)))
  have hC : IsCompact C := hc N (Subset.refl _)
  have hCO : C ⊆ O := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨hjN,ht⟩ := mem_iUnion.mp hj
    exact (hb j).2.2.1 ((hw j hjN).2.2.1 ht)
  have hφC : tsupport φ ⊆ C := closure_minimal (fun x hx => by
    by_contra hh
    apply hx
    apply Finset.sum_eq_zero
    intro i hi
    by_contra hn
    exact hh (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,subset_closure hn⟩⟩)) hC.isClosed
  have hφ (S : Finset K) (hS : S ⊆ N) :
      ContMDiff STModel 𝓘(ℝ) ∞ (fun x => ∑ i ∈ S, w i x) := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact contMDiff_const
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((hw i (hS (Finset.mem_insert_self _ _))).1).add
        (ih (fun j hj => hS (Finset.mem_insert_of_mem hj)))
  refine ⟨φ,hφ N (Subset.refl _),
    hC.of_isClosed_subset isClosed_closure hφC,hφC.trans hCO,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj,hjx⟩ := hcover x hx
    change φ x = 1
    rw [show φ x = _ from hSum x,Finset.prod_eq_zero hj (by rw [hjx,sub_self]),sub_zero]
  · intro x
    refine ⟨Finset.sum_nonneg (fun j hj => (hw j hj).2.2.2 x),?_⟩
    change φ x ≤ 1
    rw [show φ x = _ from hSum x]
    exact sub_le_self 1 (Finset.prod_nonneg fun j _ => sub_nonneg.mpr ((hb j).2.2.2 x).2)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualSmoothCutoff_onCompact
