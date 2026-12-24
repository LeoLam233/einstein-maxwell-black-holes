import TOD6_OTHER_END_ACTUAL_NATIVE_NORMAL_SPATIAL_EQUIV
import TOD6_OTHER_END_ACTUAL_NATIVE_FRAME_SUM_READS_TWO_FORMS_R2
import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_NO_FINITE_ESCAPE_R2

open Function Set
open scoped Manifold BigOperators
namespace EMClassification
open Tod4
noncomputable section

def otherEndActualNativeCoefficientSplit : (Ix4 → ℝ) ≃ₗ[ℝ] (ℝ × SpaceModel) where
  toFun u := (u 0,WithLp.toLp 2 (fun i : Ix3 => u i.succ))
  invFun v := Fin.cases v.1 (fun i : Ix3 => v.2 i)
  left_inv u := by funext i; exact Fin.cases rfl (fun _ => rfl) i
  right_inv v := by
    apply Prod.ext rfl
    apply PiLp.ext
    intro i
    rfl
  map_add' u v := by
    apply Prod.ext rfl
    apply PiLp.ext
    intro i
    rfl
  map_smul' a u := by
    apply Prod.ext rfl
    apply PiLp.ext
    intro i
    rfl

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Native coefficients and original physical tangent vectors are
equivalent on the true far end. It is the actual sum of the end axes. -/
theorem OriginalKIDEndContext.other_end_actual_native_frame_sum_is_linear_equiv
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x : SpaceModel, R < ‖x‖ →
      ∃ C : (Ix4 → ℝ) ≃ₗ[ℝ] TVec (Q.selectedEnd.ι x),
        ∀ u, C u = Q.otherEndActualNativeFrameSum x u := by
  obtain ⟨R,hR,hG⟩ := Q.raw.other_end_arbitrary_metricFloor Q.selectedEnd
  refine ⟨R,hR,?_⟩
  intro x hx
  let p := Q.selectedEnd.ι x
  let n : SpaceTimeModel := Q.selectedEnd.normal x
  let J : SpaceModel →L[ℝ] SpaceTimeModel := mfderiv CutModel STModel Q.selectedEnd.ι x
  let B : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel →ₗ[ℝ] ℝ := {
    toFun := fun u => (Q.raw.g p u).toLinearMap
    map_add' := by intro u v; ext w; exact congrArg (fun q : SpaceTimeModel →L[ℝ] ℝ => q w) (map_add (Q.raw.g p) u v)
    map_smul' := by intro a u; ext w; exact congrArg (fun q : SpaceTimeModel →L[ℝ] ℝ => q w) (map_smul (Q.raw.g p) a u) }
  have hN := Q.selectedEnd.normal_actual x (hR.trans_lt hx)
  have hP (w : SpaceModel) (hw : w ≠ 0) : 0 < B (J w) (J w) :=
    (show (0:ℝ) < (1/2)*‖w‖^2 by positivity).trans_le (hG x hx w)
  have hDim : Module.finrank ℝ (ℝ × SpaceModel) = Module.finrank ℝ SpaceTimeModel := by
    simp [SpaceModel,SpaceTimeModel,Module.finrank_prod]
  obtain ⟨L,hL⟩ := other_end_actual_normal_and_spatial_map_form_linear_equiv B J.toLinearMap n hN.1 hN.2.2 hP hDim
  refine ⟨otherEndActualNativeCoefficientSplit.trans L,?_⟩
  intro u
  change L (otherEndActualNativeCoefficientSplit u) = _
  rw [hL]
  unfold OriginalKIDEndContext.otherEndActualNativeFrameSum
  rw [Fin.sum_univ_succ]
  change u 0 • n + J (WithLp.toLp 2 (fun j : Ix3 => u j.succ)) =
    u 0 • n + ∑ i : Ix3, u i.succ • J (endUnitAxis i)
  congr 1
  simpa only [map_sum,map_smul] using
    (congrArg J (sum_smul_endUnitAxis (WithLp.toLp 2 (fun j : Ix3 => u j.succ)))).symm

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_native_frame_sum_is_linear_equiv