import TOD6_ACTUAL_PHYSICAL_SYMBOL_POSITIVE
import TOD6_HORIZON_ACTUAL_GRAPHCOS_JOINT_C1_R2
import TOD6_HORIZON_UNIFORM_ELLIPTIC

open Set Filter Function Metric
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actual_horizon_uniform_symbol_on_written_compact
    (p : M) {O : Set SpaceTimeModel} (hO : O ⊆ (extChartAt STModel p).target)
    (z : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    {K : Set (ℝ×SpaceModel)} (hK : IsCompact K) :
    let J := fluxBoxFrame 1 (by norm_num)
    let G := nullFluxBoxMetric (coordTensor H.g p) z L
    (∀ y ∈ K, z+L (J y) ∈ O ∧ chartB (coordTensor H.g p) (z+L (J y))
      (L (eAxis 0)) (L (eAxis 0)) < 0) →
    ∃ c > 0, ∀ y ∈ K, ∀ a : SpaceModel,
      c*‖a‖^2 ≤ ∑ i : Fin 3, (∑ j : Fin 3, horizonPhysicalGraphA G y.2 i y.1 j*a j)*a i := by
  dsimp only
  intro hBox
  let J := fluxBoxFrame 1 (by norm_num)
  let G := nullFluxBoxMetric (coordTensor H.g p) z L
  let Q := fun y : (ℝ×SpaceModel) × SpaceModel =>
    ∑ i : Fin 3, (∑ j : Fin 3, horizonPhysicalGraphA G y.1.2 i y.1.1 j*y.2 j)*y.2 i
  have hA (i j : Fin 3) : ContinuousOn
      (fun y : ℝ×SpaceModel => horizonPhysicalGraphA G y.2 i y.1 j) K := by
    intro y hy
    have hz := hO (hBox y hy).1
    have hd : (G (J y)).det < 0 := nullArea_affineMetric_det_negative _ _ _ _
      (actualWritten_lorentz_det_negative H.g H.lorentz p hz)
    exact ((horizon_actual_physical_graphCoefficients_joint_C1 G
      (nullArea_actual_affineMetric_contDiffAt H.g H.g_smooth p z (J y) L hz) hd).1 i j).continuousAt.continuousWithinAt
  have hC : ContinuousOn Q (K ×ˢ sphere (0:SpaceModel) 1) := by
    have hTerm (i j : Fin 3) : ContinuousOn (fun y : (ℝ×SpaceModel) × SpaceModel =>
        horizonPhysicalGraphA G y.1.2 i y.1.1 j * y.2 j * y.2 i)
        (K ×ˢ sphere (0:SpaceModel) 1) := by
      exact (((hA i j).comp continuous_fst.continuousOn (fun _ hy => hy.1)).mul
        ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn).mul
        ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn
    have hS (i : Fin 3) : ContinuousOn (fun y : (ℝ×SpaceModel) × SpaceModel =>
        (∑ j : Fin 3, horizonPhysicalGraphA G y.1.2 i y.1.1 j*y.2 j)*y.2 i)
        (K ×ˢ sphere (0:SpaceModel) 1) := by
      simp only [Fin.sum_univ_three,add_mul]
      exact ((hTerm i 0).add (hTerm i 1)).add (hTerm i 2)
    apply (((hS 0).add (hS 1)).add (hS 2)).congr
    intro y _
    simp only [Q,Fin.sum_univ_three,Pi.add_apply]
  apply horizon_graph_uniform_positive_on_compact hK Q hC
  · intro y hy a ha
    exact H.actual_horizon_physical_graph_symbol_positive p hO z L y.2 y.1 a
      (by intro h; rw [h,norm_zero] at ha; norm_num at ha) (hBox y hy).1 (hBox y hy).2
  · intro y _ r a
    unfold Q
    simp only [Fin.sum_univ_three,PiLp.smul_apply,smul_eq_mul]
    ring

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_uniform_symbol_on_written_compact