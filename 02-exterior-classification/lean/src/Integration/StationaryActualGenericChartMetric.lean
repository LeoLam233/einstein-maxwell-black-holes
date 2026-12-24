import GEODESIC_ACTUAL_CONNECTION_DIFFERENTIAL
import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2

/-! A genuinely written stationary deformation is not yet an
ambient MetricField. Smooth symmetric nondegenerate chart
coefficients nonetheless give the very same MetricConnectionAt
used by the Lorentz geometry, with production Christoffel. -/
namespace EMClassification.Tod3.StationaryRicci
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem actual_chart_finiteSum_smooth
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set SpaceTimeModel) (S : Finset Ix4) (f : Ix4→SpaceTimeModel→F)
    (hf : ∀ i∈S,ContDiffOn ℝ ∞ (f i) U) :
    ContDiffOn ℝ ∞ (fun x=>∑ i∈S,f i x) U := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c:=(0:F)))
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih (fun i hi=>hf i (Finset.mem_insert_of_mem hi)))

theorem actual_chartPartial_smoothCoefficients
    (f : SpaceTimeModel→ℝ) (U : Set SpaceTimeModel) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (d : Ix4) :
    ContDiffOn ℝ ∞ (fun x=>chartPartial f x d) U := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  let L : (SpaceTimeModel→L[ℝ] ℝ)→L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (eAxis d)
  exact L.contDiff.contDiffOn.comp hD (fun _ _=>Set.mem_univ _)

theorem actual_chartWrittenChristoffel_smooth
    (g : Cov2) (U : Set SpaceTimeModel) (hU : IsOpen U)
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun x=>g x i j) U)
    (hdet : ∀ x∈U,(g x).det≠0) (a i j : Ix4) :
    ContDiffOn ℝ ∞ (fun x=>christoffel g x a i j) U := by
  have q := actualMatrix_inverse_coefficient_contDiffOn U g hg hdet
  have p (d i j : Ix4) := actual_chartPartial_smoothCoefficients (fun x=>g x i j) U hU (hg i j) d
  have H : ContDiffOn ℝ ∞ (fun x=>∑ b : Ix4,((g x)⁻¹) a b*
      (chartPartial (fun y=>g y b j) x i+chartPartial (fun y=>g y b i) x j-
        chartPartial (fun y=>g y i j) x b)) U :=
    actual_chart_finiteSum_smooth U Finset.univ _ (fun b _=>(q a b).mul (((p i b j).add (p j b i)).sub (p b i j)))
  exact H.div contDiffOn_const (fun _ _=>by norm_num)

private theorem actual_chart_factor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set SpaceTimeModel) (f : SpaceTimeModel→ℝ) (v : F) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun x=>f x • v) U := hf.smul contDiffOn_const

theorem actual_chartMetricCLM_smooth (g : Cov2) (U : Set SpaceTimeModel)
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun x=>g x i j) U) :
    ContDiffOn ℝ ∞ (chartB g) U := by
  unfold chartB
  apply actual_chart_finiteSum_smooth
  intro i _
  apply actual_chart_finiteSum_smooth
  intro j _
  exact actual_chart_factor U _ _ (hg i j)

theorem actual_chartGammaCLM_smooth
    (g : Cov2) (U : Set SpaceTimeModel) (hU : IsOpen U)
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun x=>g x i j) U)
    (hdet : ∀ x∈U,(g x).det≠0) :
    ContDiffOn ℝ ∞ (chartGamma g) U := by
  unfold chartGamma
  apply actual_chart_finiteSum_smooth
  intro a _
  apply actual_chart_finiteSum_smooth
  intro i _
  apply actual_chart_finiteSum_smooth
  intro j _
  exact actual_chart_factor U _ _ (actual_chartWrittenChristoffel_smooth g U hU hg hdet a i j)

theorem actual_genericChartMetricConnectionAt
    (g : Cov2) (U : Set SpaceTimeModel) (hU : IsOpen U)
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun x=>g x i j) U)
    (hs : ∀ x i j,g x i j=g x j i)
    (hdet : ∀ x∈U,(g x).det≠0) (x : SpaceTimeModel) (hx : x∈U) :
    MetricConnectionAt g x := by
  have hb (z : SpaceTimeModel) (hz : z∈U) : ContDiffAt ℝ (1+1) (chartB g) z :=
    ((actual_chartMetricCLM_smooth g U hg).contDiffAt (hU.mem_nhds hz)).of_le (by simp)
  have hΓ : DifferentiableAt ℝ (chartGamma g) x :=
    ((actual_chartGammaCLM_smooth g U hU hg hdet).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have ht (u v : SpaceTimeModel) : chartGamma g x u v=chartGamma g x v u := by
    apply chartGamma_symm
    intro i j k
    rw [show (fun z=>g z i j)=(fun z=>g z j i) from funext (fun y=>hs y i j)]
  have hf (z u v : SpaceTimeModel) : chartB g z u v=chartB g z v u := by
    rw [chartB_eval,chartB_eval,Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hs z j i]
    ring
  refine ⟨hb x hx,hΓ,hf x,ht,?_⟩
  filter_upwards [hU.mem_nhds hx] with z hz
  intro d u v
  have jg : MetricJetAt g z := fun i j=>((hg i j).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  rw [chart_metric_diff_eq jg ((hb z hz).differentiableAt (by decide))]
  exact chartGamma_compatible (hdet z hz) hs (hf z) d u v

#print axioms actual_chartWrittenChristoffel_smooth
#print axioms actual_chartGammaCLM_smooth
#print axioms actual_genericChartMetricConnectionAt
end
end EMClassification.Tod3.StationaryRicci

