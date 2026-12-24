import TOD6_AFFINE_METRIC_SMOOTH
import TOD6_AFFINE_WRITTEN_ISOMETRY
import NULL_AREA_GRADIENT_CONTDIFF_R2
import GEODESIC_ACTUAL_WRITTEN_CHRISTOFFEL_REGULARITY_R2

open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section

private theorem horizon_connection_factor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set SpaceTimeModel} {f : SpaceTimeModel → ℝ} (h : ContDiffOn ℝ ∞ f s)
    (a : F) : ContDiffOn ℝ ∞ (fun x => f x • a) s := h.smul contDiffOn_const

private theorem horizon_connection_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Set SpaceTimeModel) (T : Finset Ix4)
    (f : Ix4 → SpaceTimeModel → F) (h : ∀ i ∈ T, ContDiffOn ℝ ∞ (f i) s) :
    ContDiffOn ℝ ∞ (fun x => ∑ i ∈ T, f i x) s := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c := (0 : F)))
  | insert a K ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem horizon_written_christoffel_contDiffOn
    (G : Cov2) {O : Set SpaceTimeModel} (hO : IsOpen O)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) O)
    (hDet : ∀ x ∈ O, (G x).det ≠ 0) (a i j : Ix4) :
    ContDiffOn ℝ ∞ (fun x => christoffel G x a i j) O := by
  have hInv := actualMatrix_inverse_coefficient_contDiffOn O G hG hDet
  have hD (i j k : Ix4) : ContDiffOn ℝ ∞ (fun x => chartPartial (fun y => G y i j) x k) O :=
    ((hG i j).fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
  have hs (b : Ix4) : ContDiffOn ℝ ∞ (fun x => ((G x)⁻¹) a b *
      (chartPartial (fun y => G y b j) x i + chartPartial (fun y => G y b i) x j -
       chartPartial (fun y => G y i j) x b)) O :=
    (hInv a b).mul (((hD b j i).add (hD b i j)).sub (hD i j b))
  have hsum := (((hs 0).add (hs 1)).add (hs 2)).add (hs 3)
  have hSum : ContDiffOn ℝ ∞ (fun x => ∑ b : Ix4, ((G x)⁻¹) a b *
      (chartPartial (fun y => G y b j) x i + chartPartial (fun y => G y b i) x j -
       chartPartial (fun y => G y i j) x b)) O := by
    apply hsum.congr
    intro x _
    simp only [Fin.sum_univ_four]
  exact hSum.div contDiffOn_const (fun _ _ => by norm_num)

theorem horizon_written_metricConnectionAt_of_smooth_coefficients
    (G : Cov2) {O : Set SpaceTimeModel} (hO : IsOpen O)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) O)
    (hDet : ∀ x ∈ O, (G x).det ≠ 0)
    (hSym : ∀ x i j, G x i j = G x j i)
    {x : SpaceTimeModel} (hx : x ∈ O) :
    MetricConnectionAt G x ∧ MetricJetAt G x := by
  have hΓ : ContDiffOn ℝ ∞ (chartGamma G) O := by
    unfold chartGamma
    apply horizon_connection_sum
    intro a _
    apply horizon_connection_sum
    intro i _
    apply horizon_connection_sum
    intro j _
    exact horizon_connection_factor (horizon_written_christoffel_contDiffOn G hO hG hDet a i j) _
  have hB : ContDiffOn ℝ ∞ (chartB G) O := by
    unfold chartB
    apply horizon_connection_sum
    intro i _
    apply horizon_connection_sum
    intro j _
    exact horizon_connection_factor (hG i j) _
  have hBsym (z : SpaceTimeModel) (u v : SpaceTimeModel) : chartB G z u v = chartB G z v u := by
    rw [chartB_eval,chartB_eval,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hSym z j i]
    ring
  have hJet (z : SpaceTimeModel) (hz : z ∈ O) : MetricJetAt G z :=
    fun i j => ((hG i j z hz).contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)
  have hBA := (hB x hx).contDiffAt (hO.mem_nhds hx)
  refine ⟨⟨hBA.of_le (by norm_num),((hΓ x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt
    (by norm_num),hBsym x,?_,?_⟩,hJet x hx⟩
  · exact fun u v => chartGamma_symm _ _ _ _ (fun i j k => by
      rw [show (fun y => G y i j) = (fun y => G y j i) from funext fun y => hSym y i j])
  · filter_upwards [hO.eventually_mem hx] with y hy
    intro d u v
    rw [chart_metric_diff_eq (hJet y hy)
      (((hB y hy).contDiffAt (hO.mem_nhds hy)).differentiableAt (by norm_num))]
    exact chartGamma_compatible (hDet y hy) hSym (hBsym y) d u v

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem horizon_actual_affineMetric_smooth_on_written_domain
    (g : MetricField M) (hg : SmoothTwoTensor g) (p : M)
    (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) (i j : Ix4) :
    let X := fun x : SpaceTimeModel => z₀+L x
    let G := nullFluxBoxMetric (coordTensor g p) z₀ L
    ContDiffOn ℝ ∞ (fun x => G x i j) (X ⁻¹' (extChartAt STModel p).target) := by
  dsimp only
  simp_rw [nullFluxBoxMetric_pair]
  let X := fun x : SpaceTimeModel => z₀+L x
  have hX : ContDiff ℝ ∞ X := contDiff_const.add L.contDiff
  have hB : ContDiffOn ℝ ∞ ((chartB (coordTensor g p)) ∘ X)
      (X ⁻¹' (extChartAt STModel p).target) :=
    (actualChartB_smooth g hg p).comp hX.contDiffOn (fun _ hx => hx)
  exact (hB.clm_apply (contDiffOn_const (c:=L (eAxis i)))).clm_apply
    (contDiffOn_const (c:=L (eAxis j)))

end
end EMClassification
#print axioms EMClassification.horizon_written_metricConnectionAt_of_smooth_coefficients
#print axioms EMClassification.horizon_actual_affineMetric_smooth_on_written_domain
