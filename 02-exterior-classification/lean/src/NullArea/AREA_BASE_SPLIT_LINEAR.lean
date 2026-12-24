import NULL_AREA_BASE_SPLIT_HORIZONTAL_R5
import NULL_AREA_BOX_FRAME_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Linear inclusion of the other two base coordinates in one
physical horizontal slicing. -/
def nullAreaBaseOtherLinear (i : Fin 3) : LabelPlane →L[ℝ] SpaceModel := by
  let A : LabelPlane →ₗ[ℝ] SpaceModel :=
    { toFun := fun y => (nullAreaBaseSplit i).symm (y,0)
      map_add' := by
        intro a b
        ext j
        refine Fin.succAboveCases i ?_ (fun k => ?_) j
        · change Fin.insertNth (α := fun _ : Fin 3 => ℝ) i 0 (fun l => (a+b) l) i =
              Fin.insertNth (α := fun _ : Fin 3 => ℝ) i 0 (fun l => a l) i +
              Fin.insertNth (α := fun _ : Fin 3 => ℝ) i 0 (fun l => b l) i
          simp only [Fin.insertNth_apply_same,zero_add]
        · change Fin.insertNth (α := fun _ : Fin 3 => ℝ) i 0 (fun l => (a+b) l) (i.succAbove k) =
              Fin.insertNth (α := fun _ : Fin 3 => ℝ) i 0 (fun l => a l) (i.succAbove k) +
              Fin.insertNth (α := fun _ : Fin 3 => ℝ) i 0 (fun l => b l) (i.succAbove k)
          simp only [Fin.insertNth_apply_succAbove,PiLp.add_apply]
      map_smul' := by
        intro r a
        ext j
        refine Fin.succAboveCases i ?_ (fun k => ?_) j
        · change Fin.insertNth (α := fun _ : Fin 3 => ℝ) i 0 (fun l => (r • a) l) i =
              r * Fin.insertNth (α := fun _ : Fin 3 => ℝ) i 0 (fun l => a l) i
          simp only [Fin.insertNth_apply_same,mul_zero]
        · change Fin.insertNth (α := fun _ : Fin 3 => ℝ) i 0 (fun l => (r • a) l) (i.succAbove k) =
              r * Fin.insertNth (α := fun _ : Fin 3 => ℝ) i 0 (fun l => a l) (i.succAbove k)
          simp only [Fin.insertNth_apply_succAbove,PiLp.smul_apply,smul_eq_mul] }
  exact A.toContinuousLinearMap

theorem nullAreaBaseSplit_symm_contDiff (i : Fin 3) {n : WithTop ℕ∞} :
    ContDiff ℝ n (nullAreaBaseSplit i).symm := by
  have he : (nullAreaBaseSplit i).symm = (fun a : LabelPlane × ℝ =>
    nullAreaBaseOtherLinear i a.1 + a.2 • nullAreaWrittenAxis i) := by
    funext a
    exact nullAreaBaseSplit_symm_horizontal i a.1 a.2
  rw [he]
  exact (((nullAreaBaseOtherLinear i).contDiff).comp contDiff_fst).add
    (contDiff_snd.smul contDiff_const)

end
end EMClassification
#print axioms EMClassification.nullAreaBaseSplit_symm_contDiff
