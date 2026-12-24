import NULL_AREA_GRAPH_LOCAL_EXTENSION_R4
import NULL_AREA_GRAPH_DERIV_FUBINI_R2

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- The measure-preserving coordinate split gives the exact physical
horizontal line in every one of the three directions. -/
theorem nullAreaBaseSplit_symm_horizontal (i : Fin 3) (y : LabelPlane) (t : ℝ) :
    (nullAreaBaseSplit i).symm (y,t) =
      nullAreaHorizontalLine ((nullAreaBaseSplit i).symm (y,0)) i t := by
  ext j
  change Fin.insertNth (α := fun _ : Fin 3 => ℝ) i t (fun l => y l) j =
    Fin.insertNth (α := fun _ : Fin 3 => ℝ) i 0 (fun l => y l) j + t * ((Pi.single i (1:ℝ) : Fin 3 → ℝ) j)
  let A := fun k : Fin 3 =>
    Fin.insertNth (α := fun _ : Fin 3 => ℝ) i t (fun l => y l) k =
    Fin.insertNth (α := fun _ : Fin 3 => ℝ) i 0 (fun l => y l) k +
      t * ((Pi.single i (1:ℝ) : Fin 3 → ℝ) k)
  have hEq : (∀ k, A k) ↔ A i ∧ ∀ l : Fin 2, A (i.succAbove l) := i.forall_iff_succAbove
  have h0 : A i := by simp [A,Fin.insertNth_apply_same]
  have h1 (l : Fin 2) : A (i.succAbove l) := by
    simp [A,Fin.insertNth_apply_succAbove,Fin.succAbove_ne]
  exact hEq.mpr ⟨h0,h1⟩ j

theorem nullAreaBaseSplit_symm_horizontal_hasDerivAt (i : Fin 3) (y : LabelPlane) (t : ℝ) :
    HasDerivAt (fun r : ℝ => (nullAreaBaseSplit i).symm (y,r)) (nullAreaWrittenAxis i) t := by
  have hfun : (fun r : ℝ => (nullAreaBaseSplit i).symm (y,r)) =
      nullAreaHorizontalLine ((nullAreaBaseSplit i).symm (y,0)) i :=
    funext (nullAreaBaseSplit_symm_horizontal i y)
  rw [hfun]
  unfold nullAreaHorizontalLine
  simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (nullAreaWrittenAxis i)).const_add
    ((nullAreaBaseSplit i).symm (y,0)))

theorem nullAreaBaseSplit_height_hasDerivAt (i : Fin 3) (y : LabelPlane) (t : ℝ)
    {b : SpaceModel → ℝ} (h : DifferentiableAt ℝ b ((nullAreaBaseSplit i).symm (y,t))) :
    HasDerivAt (fun r : ℝ => b ((nullAreaBaseSplit i).symm (y,r)))
      (fderiv ℝ b ((nullAreaBaseSplit i).symm (y,t)) (nullAreaWrittenAxis i)) t :=
  h.hasFDerivAt.comp_hasDerivAt t (nullAreaBaseSplit_symm_horizontal_hasDerivAt i y t)

end
end EMClassification
#print axioms EMClassification.nullAreaBaseSplit_symm_horizontal
#print axioms EMClassification.nullAreaBaseSplit_symm_horizontal_hasDerivAt
#print axioms EMClassification.nullAreaBaseSplit_height_hasDerivAt
