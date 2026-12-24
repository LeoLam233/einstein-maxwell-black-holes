import GEODESIC_ACTUAL_CHART_CONNECTION

open Set Function Filter
open scoped Topology
namespace EMClassification
noncomputable section

theorem chartDB_add₁ (G : Cov2) (x u v w d : SpaceTimeModel) :
    chartDB G x (u+v) w d = chartDB G x u w d + chartDB G x v w d := by
  simp only [chartDB,map_add,add_mul,Finset.sum_add_distrib]

theorem chartDB_add₂ (G : Cov2) (x u v w d : SpaceTimeModel) :
    chartDB G x d (u+v) w = chartDB G x d u w + chartDB G x d v w := by
  simp only [chartDB,PiLp.add_apply,add_mul,mul_add,Finset.sum_add_distrib]

theorem chartDB_add₃ (G : Cov2) (x u v w d : SpaceTimeModel) :
    chartDB G x d w (u+v) = chartDB G x d w u + chartDB G x d w v := by
  simp only [chartDB,PiLp.add_apply,mul_add,Finset.sum_add_distrib]

theorem chartDB_symm {G : Cov2} (hs : ∀ y i j, G y i j = G y j i)
    (x d v w : SpaceTimeModel) :
    chartDB G x d v w = chartDB G x d w v := by
  unfold chartDB
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show (fun y => G y j i) = (fun y => G y i j) from funext fun y => hs y j i,
    mul_comm (v j) (w i)]

theorem chartGamma_diagonal (G : Cov2) (x : SpaceTimeModel) (hd : (G x).det ≠ 0)
    (v w : SpaceTimeModel) :
    chartB G x w (chartGamma G x v v) =
    chartDB G x v w v - chartDB G x w v v / 2 := by
  have h := chartB_acceleration G x v w hd
  rw [chartGamma_geodesic,map_neg] at h
  linarith only [h]

theorem chartGamma_lower {G : Cov2} {x : SpaceTimeModel} (hd : (G x).det ≠ 0)
    (hs : ∀ y i j, G y i j = G y j i) (w u v : SpaceTimeModel) :
    2 * chartB G x w (chartGamma G x u v) =
      chartDB G x u w v + chartDB G x v w u - chartDB G x w u v := by
  have he : chartGamma G x v u = chartGamma G x u v :=
    chartGamma_symm G x v u (fun i j k => by
      rw [show (fun y => G y i j) = (fun y => G y j i) from funext fun y => hs y i j])
  have h := chartGamma_diagonal G x hd (u+v) w
  simp only [map_add,add_apply,he,chartDB_add₁,chartDB_add₂,chartDB_add₃] at h
  rw [chartDB_symm hs x w v u] at h
  linarith only [h,chartGamma_diagonal G x hd u w,chartGamma_diagonal G x hd v w]

theorem chartGamma_compatible {G : Cov2} {x : SpaceTimeModel} (hd : (G x).det ≠ 0)
    (hs : ∀ y i j, G y i j = G y j i)
    (hb : ∀ v w, chartB G x v w = chartB G x w v) (d v w : SpaceTimeModel) :
    chartDB G x d v w =
      chartB G x (chartGamma G x d v) w + chartB G x v (chartGamma G x d w) := by
  rw [hb _ w]
  have h := chartGamma_lower hd hs w d v
  rw [chartDB_symm hs x d w v,chartDB_symm hs x v w d] at h
  have h' := chartGamma_lower hd hs v d w
  rw [chartDB_symm hs x w v d] at h'
  linarith only [h,h']

theorem coordTensor_symm {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    (g : MetricField M) (hg : LorentzSignature g) (p : M) (x : SpaceTimeModel) (i j : Ix4) :
    coordTensor g p x i j = coordTensor g p x j i :=
  actualMetric_symmetry g hg _ _ _

end
end EMClassification
#print axioms EMClassification.chartDB_add₁
#print axioms EMClassification.chartDB_add₂
#print axioms EMClassification.chartDB_add₃
#print axioms EMClassification.chartDB_symm
#print axioms EMClassification.chartGamma_diagonal
#print axioms EMClassification.chartGamma_lower
#print axioms EMClassification.chartGamma_compatible
#print axioms EMClassification.coordTensor_symm
