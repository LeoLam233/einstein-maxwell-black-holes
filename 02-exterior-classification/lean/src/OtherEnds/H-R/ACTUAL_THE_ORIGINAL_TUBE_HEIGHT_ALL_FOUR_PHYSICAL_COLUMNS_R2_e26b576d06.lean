import TOD6_HORIZON_GENERATOR_CANONICAL_TUBE_PARAMETER_COLUMNS_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_FINITE_TUBE_POINTWISE_PAYS_PATH_JETS_R5
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section

def originalTerminalToPhysicalTubeParameters : OriginalGeneratorTubeParameters ≃L[ℝ] OriginalGeneratorTubeParameters where
  toFun x:=(x.2.2,(x.2.1,x.1))
  invFun x:=(x.2.2,(x.2.1,x.1))
  left_inv x:=by rfl
  right_inv x:=by rfl
  map_add' x y:=by rfl
  map_smul' c x:=by rfl
  continuous_toFun:=continuous_snd.snd.prodMk (continuous_snd.fst.prodMk continuous_fst)
  continuous_invFun:=continuous_snd.snd.prodMk (continuous_snd.fst.prodMk continuous_fst)

theorem actual_terminal_and_physical_tube_coordinates_have_the_same_norm_and_the_three_original_kinds_of_jet
    (q:OriginalGeneratorTubeParameters) (v:ℝ×ℝ):
    ‖originalTerminalToPhysicalTubeParameters q‖=‖q‖ ∧
      originalTerminalToPhysicalTubeParameters (horizonTubeS (B:=ℝ×ℝ))=(0,(0,1)) ∧
      originalTerminalToPhysicalTubeParameters (horizonTubeR (B:=ℝ×ℝ))=(1,(0,0)) ∧
      originalTerminalToPhysicalTubeParameters (horizonTubeB v)=(0,(v,0)) := by
  refine ⟨?_,rfl,rfl,rfl⟩
  change ‖(q.2.2,(q.2.1,q.1))‖=‖q‖
  simp only [Prod.norm_def,max_comm,max_left_comm]

theorem actual_terminal_time_first_order_reads_the_same_physical_tube_C2_room_and_its_full_frechet_differential
    {M E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Ψ:OriginalGeneratorTubeParameters→M)
    (e:M→E) (U:Set M) (q:OriginalGeneratorTubeParameters):
    let B:=originalTerminalToPhysicalTubeParameters
    let F:=Ψ ∘ B
    (∀ᶠ x in 𝓝 (B q),Ψ x∈U) →
    ContDiffAt ℝ (1+1) (e ∘ Ψ) (B q) →
      (∀ᶠ x in 𝓝 q,F x∈U) ∧ ContDiffAt ℝ (1+1) (e ∘ F) q ∧
        fderiv ℝ (e ∘ F) q=(fderiv ℝ (e ∘ Ψ) (B q)).comp B.toContinuousLinearMap := by
  dsimp only
  intro hs hd
  let B:=originalTerminalToPhysicalTubeParameters
  refine ⟨B.continuous.continuousAt.tendsto.eventually hs,hd.comp q B.contDiff.contDiffAt,?_⟩
  exact ((hd.differentiableAt (by norm_num)).hasFDerivAt.comp q B.toContinuousLinearMap.hasFDerivAt).fderiv

end
end EMClassification
#print axioms EMClassification.actual_terminal_and_physical_tube_coordinates_have_the_same_norm_and_the_three_original_kinds_of_jet
#print axioms EMClassification.actual_terminal_time_first_order_reads_the_same_physical_tube_C2_room_and_its_full_frechet_differential
