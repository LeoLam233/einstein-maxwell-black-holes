import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_TUBE_HEIGHT_FIRST_COORDINATES_AND_THE_AFFINE_TERMINAL_TIME_FIRST_COORDINATES_ARE_THE_SAME_ISOMETRIC_PARAMETER_ROOM_WITH_THE_EXACT_PERMUTATION_OF_ALL_FOUR_PHYSICAL_COLUMNS_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_EUCLIDEAN_SCREEN_TUBE_R3
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

abbrev RealAffineTerminalTubeParameters:=ℝ×(HorizonPhysicalScreen×ℝ)

def originalEuclideanTimeFirstTubeRebase : RealAffineTerminalTubeParameters ≃L[ℝ] OriginalGeneratorTubeParameters :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (horizonPhysicalScreenPairEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))).trans
    originalTerminalToPhysicalTubeParameters

theorem true_original_signed_terminal_and_physical_tube_labels_agree_with_both_direction_prices_and_exact_euclidean_energy
    (q:RealAffineTerminalTubeParameters) (v:HorizonPhysicalScreen):
    let A:=originalEuclideanTimeFirstTubeRebase
    A q=(q.2.2,((q.2.1 0,q.2.1 1),q.1)) ∧ A (horizonTubeR (B:=HorizonPhysicalScreen))=(1,(0,0)) ∧
      A (horizonTubeS (B:=HorizonPhysicalScreen))=(0,(0,1)) ∧ A (horizonTubeB v)=(0,((v 0,v 1),0)) ∧
      ‖A q‖≤‖A.toContinuousLinearMap‖*‖q‖ ∧ ‖q‖≤‖A.symm.toContinuousLinearMap‖*‖A q‖ ∧
      ‖v‖^2=(v 0)^2+(v 1)^2 := by
  let A:=originalEuclideanTimeFirstTubeRebase
  refine ⟨rfl,rfl,rfl,rfl,A.toContinuousLinearMap.le_opNorm q,?_,?_⟩
  · simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using A.symm.toContinuousLinearMap.le_opNorm (A q)
  · rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [Real.norm_eq_abs,sq_abs]

theorem actual_true_written_Euclidean_terminal_jet_is_the_same_original_physical_tube_jet_after_the_two_registered_parameter_changes
    {M Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F:OriginalGeneratorTubeParameters→M) (e:M→Y)
    (q:RealAffineTerminalTubeParameters) (h:DifferentiableAt ℝ (e ∘ F) (originalEuclideanTimeFirstTubeRebase q)):
    let A:=originalEuclideanTimeFirstTubeRebase
    let G:=F ∘ A
    ∀ v:RealAffineTerminalTubeParameters,fderiv ℝ (e ∘ G) q v=fderiv ℝ (e ∘ F) (A q) (A v) := by
  exact fun v => DFunLike.congr_fun (h.hasFDerivAt.comp q originalEuclideanTimeFirstTubeRebase.toContinuousLinearMap.hasFDerivAt).fderiv v

end
end EMClassification
#print axioms EMClassification.true_original_signed_terminal_and_physical_tube_labels_agree_with_both_direction_prices_and_exact_euclidean_energy
#print axioms EMClassification.actual_true_written_Euclidean_terminal_jet_is_the_same_original_physical_tube_jet_after_the_two_registered_parameter_changes
