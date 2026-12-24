import TOD6_HORIZON_ACTUAL_CORNER_TRANSLATED_GAMMA_TWO_HEIGHT_BOUNDS_R2
import TOD6_HORIZON_ACTUAL_WEDGE_TRUE_CHRISTOFFEL_UNIFORM_LOCAL_R5
import TOD6_HORIZON_ACTUAL_WEDGE_UNIFORM_SAME_HEIGHT_HESSIAN_PRICES_R6
import TOD6_HORIZON_ACTUAL_CORNER_TRANSLATED_GRAPH_CONORMAL_ZERO_R4

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A true common cone box pays the full original Hessian prices
for both heights, without a zero-Christoffel coordinate assumption. -/
theorem ClassificationInput.actual_corner_true_common_physical_Hessian_prices
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (z : SpaceTimeModel)
    (hz : z ∈ (extChartAt STModel p).target)
    (F : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) (P Q : SpaceModel → ℝ)
    (K L : NNReal) (hP : LipschitzWith K P) (hQ : LipschitzWith L Q)
    (hP₀ : P 0 = 0) (hQ₀ : Q 0 = 0)
    (U : Set SpaceModel) (hU : IsOpen U)
    (hPD : ContDiffOn ℝ (1+1) P U) (hQD : ContDiffOn ℝ (1+1) Q U)
    (hTG : ∀ x ∈ U, ∀ b ∈ ({P,Q}:Set (SpaceModel → ℝ)), ∀ u v : SpaceModel, ∃ w,
      fderiv ℝ (fun s => z+normWedgeGraph F b s) x w =
        immersionSecond (coordTensor H.g p) (fun s => z+normWedgeGraph F b s) x u v) :
    ∃ r > (0:ℝ), ∃ C : NNReal, ∀ x ∈ U ∩ ball (0:SpaceModel) r,
      (∀ b ∈ ({P,Q}:Set (SpaceModel → ℝ)), ‖fderiv ℝ (fderiv ℝ b) x‖ ≤ C) ∧
      ‖fderiv ℝ (fderiv ℝ (P-Q)) x‖ ≤ (C:ℝ)*(|P x-Q x|+‖fderiv ℝ P x-fderiv ℝ Q x‖) := by
  obtain ⟨r,hr,K₀,hB,hN,hL⟩ := H.original_wedge_true_chart_christoffel_uniform_local p hz
  let B := closedBall z r
  have hPlot (b : SpaceModel → ℝ) (hb : Continuous b) (hb₀ : b 0 = 0) :
      ∀ᶠ x in 𝓝 (0:SpaceModel), z+normWedgeGraph F b x ∈ B := by
    have hc : Continuous (fun x => z+normWedgeGraph F b x) :=
      continuous_const.add (F.continuous.comp (hb.prodMk continuous_id))
    have hZ : z+normWedgeGraph F b 0 = z := by change z+F (b 0,0) = z; rw [hb₀,←Prod.zero_eq_mk,map_zero,add_zero]
    have hn : B ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hr)) ball_subset_closedBall
    exact hc.continuousAt.tendsto.eventually (hZ.symm ▸ hn)
  obtain ⟨ρ,hρ,hNear⟩ := Metric.mem_nhds_iff.mp
    ((hPlot P hP.continuous hP₀).and (hPlot Q hQ.continuous hQ₀))
  let W := U ∩ ball (0:SpaceModel) ρ
  have hW : IsOpen W := hU.inter isOpen_ball
  have hPlace (x : SpaceModel) (hx : x ∈ W) (b : SpaceModel → ℝ) (hb : b ∈ ({P,Q}:Set (SpaceModel → ℝ))) :
      z+normWedgeGraph F b x ∈ B := by
    rcases (show b = P ∨ b = Q from by simpa only [mem_insert_iff,mem_singleton_iff] using hb)
      with rfl|rfl
    · exact (hNear hx.2).1
    · exact (hNear hx.2).2
  obtain ⟨J,hJet,hGap⟩ := H.actual_corner_translated_gamma_uniform_two_heights p z F P Q W B hB hPlace K₀ hN hL
  have hCurved (x : SpaceModel) (hx : x ∈ W) (b : SpaceModel → ℝ) (hb : b ∈ ({P,Q}:Set (SpaceModel → ℝ))) :
      ∀ u v, normWedgeConormal F b x
        (immersionSecond (nullFluxBoxMetric (coordTensor H.g p) z (ContinuousLinearEquiv.refl ℝ SpaceTimeModel))
          (normWedgeGraph F b) x u v) = 0 := by
    have hC : ContDiffOn ℝ (1+1) b U := by
      rcases (show b = P ∨ b = Q from by simpa only [mem_insert_iff,mem_singleton_iff] using hb) with rfl|rfl
      · exact hPD
      · exact hQD
    exact H.actual_corner_hessian_of_true_translated_totally_geodesic_graph p z F b U hU hx.1 hC
      (hB (hPlace x hx b hb)) (hTG x hx.1 b hb)
  obtain ⟨C,hC⟩ := horizon_true_wedge_uniform_common_height_hessian_prices _ F P Q K L hP hQ W hW
    (hPD.mono inter_subset_left) (hQD.mono inter_subset_left) hCurved J hJet hGap
  exact ⟨ρ,hρ,C,hC⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_corner_true_common_physical_Hessian_prices
