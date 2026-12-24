import TOD6_OTHER_END_ACTUAL_INTRINSIC_PRESSURE_ANY_EXACT_TWO_FIELDS_R4
import TOD6_OTHER_END_ACTUAL_EXACT_CUT_ROW_PRESSURE_AND_AXIS
open Set Filter Matrix
open scoped Topology Matrix
namespace EMClassification
noncomputable section

/-- Genuine inward unit cut normals of a particular original side.
Repeating the ordinary defining function is permitted; at a corner
both actual functions may be used, one at a time, as the active row. -/
def OtherEndExactWrittenSideUnitNormalAt
    {M : Type*} [TopologicalSpace M] (j : SpaceModel → M) (x : SpaceModel)
    (L : Filter M) (h : Matrix Ix3 Ix3 ℝ) (v : SpaceModel) : Prop :=
  ∃ A : Set M, ∃ f g : SpaceModel → ℝ, ∃ c : ℝ,
    𝓝[A] (j x) = L ∧
    (∀ᶠ y in 𝓝 x, j y ∈ A ↔ 0 < f y ∧ 0 < g y) ∧
    f x = 0 ∧ g x = 0 ∧ DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ g x ∧
    fderiv ℝ g x ≠ 0 ∧ 0 < c ∧ endMatrixPair h v v = 1 ∧
    ∀ w, fderiv ℝ f x w = c*endMatrixPair h w v

/-- An intrinsic pressure admits a genuine unit normal, and reads the
same physical pairing on every genuine unit normal of its own side. -/
theorem other_end_actual_intrinsic_pressure_equals_all_own_unit_normal_pairings
    {M : Type*} [TopologicalSpace M] (j : SpaceModel → M) (x e : SpaceModel)
    (L : Filter M) (h : Matrix Ix3 Ix3 ℝ) (I : SpaceModel → Matrix Ix3 Ix3 ℝ)
    (U : SpaceModel → SpaceModel) (P : ℝ)
    (hj : ContinuousAt j x) (hDet : IsUnit h.det) (hI : I x = h⁻¹)
    (hPos : ∀ v ≠ 0, 0 < endMatrixPair h v v)
    (hP : OtherEndWrittenInwardPressureAt j x e L I U P) :
    let N := {v | OtherEndExactWrittenSideUnitNormalAt j x L h v}
    N.Nonempty ∧ (∀ v ∈ N, endMatrixPair h v v = 1 ∧ P = endMatrixPair h (U x) v) := by
  intro N
  constructor
  · obtain ⟨A,f,g,hA,hS,hf0,hg0,hf,hg,hFe,hGe,_,_⟩ := hP
    have hNF : fderiv ℝ f x ≠ 0 := by
      intro h
      rw [h,_root_.zero_apply] at hFe
      exact (lt_irrefl (0:ℝ)) hFe
    have hNG : fderiv ℝ g x ≠ 0 := by
      intro h
      rw [h,_root_.zero_apply] at hGe
      exact (lt_irrefl (0:ℝ)) hGe
    obtain ⟨hLen,hUnit,hD⟩ := other_end_actual_raised_conormal_unit_same_metric h I f x
      hDet hI hPos hNF
    exact ⟨otherEndWrittenUnitConormal I f x,A,f,g,otherEndWrittenConormalLength I f x,
      hA,hS,hf0,hg0,hf,hg,hNG,hLen,hUnit,hD⟩
  · rintro v ⟨A,f,g,c,hA,hS,hf0,hg0,hf,hg,hNG,hc,hUnit,hD⟩
    have hNF : fderiv ℝ f x ≠ 0 := by
      intro h
      have he := hD v
      rw [h,_root_.zero_apply,hUnit,mul_one] at he
      exact hc.ne' he.symm
    obtain ⟨_,_,hV,_⟩ := other_end_actual_intrinsic_pressure_reads_any_exact_two_continued_fields
      j x e A L I U P hj hP f g hA hS hf hg hf0 hg0 hNF hNG
    obtain ⟨_,hRead,_⟩ := other_end_actual_exact_positive_cut_row_reads_pressure_and_axis
      h I f U x v v c 1 hc zero_lt_one hDet hI hUnit hD hUnit.ge
    exact ⟨hUnit,hV.trans hRead⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_intrinsic_pressure_equals_all_own_unit_normal_pairings
