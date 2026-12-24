import NULL_AREA_CHART_VOLUME_LOG

open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification

theorem chartVolume_differentiable (G : Cov2) (x : SpaceTimeModel)
    (hG : MetricJetAt G x) (hdet : (G x).det < 0) :
    DifferentiableAt ℝ (chartVolumeDensity G) x := by
  have hD : DifferentiableAt ℝ (fun y => (G y).det) x := by
    simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
    apply DifferentiableAt.fun_sum
    intro σ _
    apply DifferentiableAt.const_mul
    have hp (s : Finset Ix4) : DifferentiableAt ℝ
        (fun y => ∏ i ∈ s, G y (σ i) i) x := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        simp only [Finset.prod_insert hi]
        exact (hG (σ i) i).mul ih
    exact hp Finset.univ
  have h := hD.neg.sqrt (neg_ne_zero.mpr hdet.ne)
  have he : (fun y => Real.sqrt (-((G y).det))) =ᶠ[𝓝 x] chartVolumeDensity G :=
    (hD.continuousAt.eventually (Iio_mem_nhds hdet)).mono (fun y hy =>
      (congrArg Real.sqrt (abs_of_neg hy)).symm)
  exact h.congr_of_eventuallyEq he.symm

theorem chartVolume_weighted_actual (G : Cov2) (X : SpaceTimeModel → SpaceTimeModel)
    (x : SpaceTimeModel) (hG : MetricJetAt G x)
    (hs : (G x).transpose = G x) (hdet : (G x).det < 0)
    (hX : ∀ i, DifferentiableAt ℝ (fun y => X y i) x) :
    chartWeightedDivergence (chartVolumeDensity G) X x =
      chartVolumeDensity G x * chartVectorDivergence G X x := by
  have hvol := chartVolume_differentiable G x hG hdet
  have hinv : ((G x)⁻¹).transpose = (G x)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hs]
  have hsym (i b : Ix4) : ((G x)⁻¹) i b = ((G x)⁻¹) b i :=
    (congrArg (fun B : Matrix Ix4 Ix4 ℝ => B i b) hinv).symm
  exact chartWeightedDivergence_read G (chartVolumeDensity G) X x hvol hX
    (fun j => chartVolume_log_partial G x j hdet hG hvol hsym)

end EMClassification
#print axioms EMClassification.chartVolume_differentiable
#print axioms EMClassification.chartVolume_weighted_actual
