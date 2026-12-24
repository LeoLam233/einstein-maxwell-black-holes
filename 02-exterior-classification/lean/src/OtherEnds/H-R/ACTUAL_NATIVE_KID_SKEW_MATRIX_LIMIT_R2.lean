import TOD2_ANY_END_KID_COMMON_LIMITS_R5
import TOD6_OTHER_END_ACTUAL_UNIFORM_RADIAL_PRICE_TO_TENDSTO
open Set Filter Function
open scoped Topology Manifold Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def OriginalKIDEndContext.actualOtherEndNativeKillingSkewMatrix
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (x : SpaceModel) : Matrix Ix4 Ix4 ℝ :=
  Q.normOriginalGlobalKillingSkew x

theorem OriginalKIDEndContext.actual_other_end_native_Killing_matrix_is_alternating
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (x : SpaceModel) (i j : Ix4) :
    Q.actualOtherEndNativeKillingSkewMatrix x i j = -Q.actualOtherEndNativeKillingSkewMatrix x j i := by
  unfold OriginalKIDEndContext.actualOtherEndNativeKillingSkewMatrix
    OriginalKIDEndContext.normOriginalGlobalKillingSkew
  rw [Tod4.actualExteriorOne_eval,Tod4.actualExteriorOne_eval]
  simp only [Tod4.exteriorOneAt,sub_apply,ContinuousLinearMap.flip_apply]
  ring

/-- The true lower skew limit is in the same fixed frame on every
escaping sequence. A matrix representation here is only reassociation
of the already verified (i,j)-slot KID field. -/
theorem OriginalKIDEndContext.actual_other_end_native_Killing_skew_one_common_matrix
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ F : Matrix Ix4 Ix4 ℝ,
      (∀ i j, F i j = -F j i) ∧
      (∀ (x : ℕ → SpaceModel), Tendsto (fun n => ‖x n‖) atTop atTop →
        ∀ i j, Tendsto (fun n => Q.actualOtherEndNativeKillingSkewMatrix (x n) i j) atTop (𝓝 (F i j))) ∧
      (F = 0 → ∀ u : SpaceModel, ‖u‖ = 1 →
        Tendsto (fun r : ℝ => Q.normOriginalKIDSkewVec (r • u)) atTop (𝓝 0)) := by
  obtain ⟨R,_,C,_,z,hRay,hRate,_⟩ := Q.original_arbitrary_end_actual_skew_and_translation_or_zero
  let F : Matrix Ix4 Ix4 ℝ := fun i j => z (i,j)
  have hLim := other_end_actual_uniform_radial_price_to_tendsto
    Q.normOriginalKIDSkewVec z Q.selectedEnd.exponent C R Q.selectedEnd.af.1
    (fun y hy => (hRate y hy.le).2)
  have hMany (x : ℕ → SpaceModel) (hX : Tendsto (fun n => ‖x n‖) atTop atTop) (i j : Ix4) :
      Tendsto (fun n => Q.actualOtherEndNativeKillingSkewMatrix (x n) i j) atTop (𝓝 (F i j)) := by
    have hX' : Tendsto x atTop (comap (fun y : SpaceModel => ‖y‖) atTop) := tendsto_comap_iff.mpr hX
    exact ((continuous_apply (i,j)).tendsto z).comp (hLim.comp hX')
  refine ⟨F,?_ ,hMany,?_⟩
  · intro i j
    let x := fun n : ℕ => (n:ℝ) • endUnitAxis (0:Ix3)
    have hX : Tendsto (fun n => ‖x n‖) atTop atTop := by
      simpa [x,norm_smul,norm_original_end_axis_unit] using tendsto_natCast_atTop_atTop
    exact tendsto_nhds_unique (hMany x hX i j)
      ((hMany x hX j i).neg.congr' (Eventually.of_forall (fun n =>
        (Q.actual_other_end_native_Killing_matrix_is_alternating (x n) i j).symm)))
  · intro hZero
    have hz : z = 0 := by
      funext z'
      exact congrArg (fun A : Matrix Ix4 Ix4 ℝ => A z'.1 z'.2) hZero
    simpa only [hz] using hRay

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.actual_other_end_native_Killing_matrix_is_alternating
#print axioms EMClassification.OriginalKIDEndContext.actual_other_end_native_Killing_skew_one_common_matrix
