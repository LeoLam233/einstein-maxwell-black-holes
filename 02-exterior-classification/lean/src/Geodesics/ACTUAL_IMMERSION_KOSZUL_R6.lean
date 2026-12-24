import GEODESIC_ACTUAL_NORMAL_ENERGY
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import DOC_ACTUAL_AF_MATRIX_PAIR_R2
import DOC_ACTUAL_END_METRIC_READ_R3
import GEODESIC_ACTUAL_NORMAL_STATION
import GEODESIC_ACTUAL_CHART_CONNECTION

open Set Function Filter
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def immersionMetric (G : Cov2) (j : E → SpaceTimeModel) (x u v : E) : ℝ :=
  chartB G (j x) (fderiv ℝ j x u) (fderiv ℝ j x v)

def immersionDM (G : Cov2) (j : E → SpaceTimeModel) (x d u v : E) : ℝ :=
  fderiv ℝ (fun y => immersionMetric G j y u v) x d

/-- The covariant acceleration of a straight source line, in the
actual ambient chart. The spray already carries the minus sign. -/
def immersionA (G : Cov2) (j : E → SpaceTimeModel) (x v : E) : SpaceTimeModel :=
  fderiv ℝ (fderiv ℝ j) x v v - (geodesicField G (j x,fderiv ℝ j x v)).2

theorem actual_smul_slot_diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : E → ℝ} {x : E} (ha : DifferentiableAt ℝ a x) (v : F) :
    DifferentiableAt ℝ (fun y => a y • v) x := ha.smul (differentiableAt_const v)

theorem MetricJetAt.chartB_diff {G : Cov2} {x : SpaceTimeModel} (hg : MetricJetAt G x) :
    DifferentiableAt ℝ (chartB G) x := by
  unfold chartB
  refine DifferentiableAt.fun_sum (𝕜:=ℝ) (x:=x) (u:=Finset.univ) (A:=fun (i : Ix4) y =>
    ∑ k, G y i k • (axisRead i).smulRight (axisRead k)) ?_
  intro i _
  refine DifferentiableAt.fun_sum (𝕜:=ℝ) (x:=x) (u:=Finset.univ) (A:=fun (k : Ix4) y =>
    G y i k • (axisRead i).smulRight (axisRead k)) ?_
  intro k _
  exact actual_smul_slot_diff (F:=ChartBilinear) (hg i k)
    ((axisRead i).smulRight (axisRead k))

variable {G : Cov2} {j : E → SpaceTimeModel} {x : E}

theorem immersionMetric_diff (hg : MetricJetAt G (j x)) (hj : ContDiffAt ℝ (1+1) j x) (u v : E) :
    DifferentiableAt ℝ (fun y => immersionMetric G j y u v) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ j) x :=
    hj.fderiv_right_succ.differentiableAt (by decide)
  have hk : DifferentiableAt ℝ (chartB G ∘ j) x :=
    DifferentiableAt.comp x (f:=j) (g:=chartB G) hg.chartB_diff (hj.differentiableAt (by decide))
  exact (hk.clm_apply (hd.clm_apply (differentiableAt_const u))).clm_apply
    (hd.clm_apply (differentiableAt_const v))

theorem immersionDM_expand (hg : MetricJetAt G (j x)) (hj : ContDiffAt ℝ (1+1) j x) (d u v : E) :
    immersionDM G j x d u v =
      chartDB G (j x) (fderiv ℝ j x d) (fderiv ℝ j x u) (fderiv ℝ j x v) +
      chartB G (j x) (fderiv ℝ (fderiv ℝ j) x d u) (fderiv ℝ j x v) +
      chartB G (j x) (fderiv ℝ j x u) (fderiv ℝ (fderiv ℝ j) x d v) := by
  let r := fun t : ℝ => x + t • d
  have h0 : r 0 = x := by simp [r]
  have hr : HasDerivAt r d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x
  have hJ : DifferentiableAt ℝ (fderiv ℝ j) x :=
    hj.fderiv_right_succ.differentiableAt (by decide)
  have hp : HasDerivAt (j ∘ r) (fderiv ℝ j x d) 0 :=
    (hj.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hr h0.symm
  have ha (w : E) : HasDerivAt (fun t => fderiv ℝ j (r t) w)
      (fderiv ℝ (fderiv ℝ j) x d w) 0 := by
    have hh := (hJ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hr h0.symm).clm_apply (hasDerivAt_const (0:ℝ) w)
    simpa using hh
  have hm := (immersionMetric_diff hg hj u v).hasFDerivAt.comp_hasDerivAt_of_eq 0 hr h0.symm
  have hc := chartB_along G _ _ _ (show MetricJetAt G ((j ∘ r) 0) by
    rw [comp_apply,h0]; exact hg) hp (ha u) (ha v)
  simp only [comp_apply,h0] at hc
  exact hm.unique hc

/-- Diagonal pullback Koszul formula. It also applies to changes
between ambient charts, and does not require the source to be Riemannian. -/
theorem immersionA_koszul (hg : MetricJetAt G (j x)) (hdet : (G (j x)).det ≠ 0)
    (hs : ∀ a b, chartB G (j x) a b = chartB G (j x) b a)
    (hj : ContDiffAt ℝ (1+1) j x) (w v : E) :
    chartB G (j x) (fderiv ℝ j x w) (immersionA G j x v) =
      immersionDM G j x v w v - immersionDM G j x w v v / 2 := by
  have hsym := hj.isSymmSndFDerivAt (by simp;decide)
  rw [immersionA,map_sub,chartB_acceleration G _ _ _ hdet,
    immersionDM_expand hg hj,immersionDM_expand hg hj,hsym w v,
    hs (fderiv ℝ j x v) (fderiv ℝ (fderiv ℝ j) x v w)]
  ring

end
end EMClassification

open Set Filter Function
open scoped Manifold ContDiff Topology
namespace EMClassification
noncomputable section

theorem endMatrixPair_read (B : SpaceModel →L[ℝ] SpaceModel →L[ℝ] ℝ)
    (v w : SpaceModel) :
    endMatrixPair (fun i j => B (endUnitAxis i) (endUnitAxis j)) v w = B v w := by
  have h : B v w = B (∑ i, v i • endUnitAxis i) (∑ j, w j • endUnitAxis j) := by
    rw [sum_smul_endUnitAxis,sum_smul_endUnitAxis]
  rw [h]
  simp only [endMatrixPair,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem endMatrixPair_pullback (B : ChartBilinear) (J : SpaceModel →L[ℝ] SpaceTimeModel)
    (v w : SpaceModel) :
    endMatrixPair (fun i j => B (J (endUnitAxis i)) (J (endUnitAxis j))) v w = B (J v) (J w) :=
  endMatrixPair_read (((B.comp J).flip.comp J).flip) v w

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

theorem endH_read_in_chart (g : MetricField M) (ι : SpaceModel → M) (p : M)
    {x : SpaceModel} (hx : ι x ∈ (extChartAt STModel p).source)
    (hι : ContMDiffAt CutModel STModel ∞ ι x) (i j : Ix3) :
    endH g ι x i j =
      immersionMetric (coordTensor g p) ((extChartAt STModel p) ∘ ι) x (endUnitAxis i) (endUnitAxis j) := by
  let e := extChartAt STModel p
  have he := mdifferentiableAt_extChartAt (I:=STModel) (x:=p)
    (show ι x ∈ (chartAt SpaceTimeModel p).source by simpa only [extChartAt_source] using hx)
  have h (v : SpaceModel) : fderiv ℝ (e ∘ ι) x v =
      chartForward p (ι x) (mfderiv CutModel STModel ι x v) := by
    rw [← mfderiv_eq_fderiv,mfderiv_comp x he (hι.mdifferentiableAt (by simp))]
    rfl
  rw [endH_is_actual_pair g ι x hι,immersionMetric,comp_apply,chartB_read_at_source g p _ hx,
    h,h]
  exact (congrArg₂ (fun u v => g (ι x) u v) (chartBackward_forward p _ hx (mfderiv CutModel STModel ι x (endUnitAxis i)))
    (chartBackward_forward p _ hx (mfderiv CutModel STModel ι x (endUnitAxis j)))).symm

end
end EMClassification

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

open scoped ContDiff
noncomputable section

variable (H : ClassificationInput (M:=M) (S:=S))

abbrev endMap (p : M) := (extChartAt STModel p) ∘ H.selectedEnd.ι
abbrev endMetric := endH H.g H.selectedEnd.ι
abbrev endSecond := endK H.g H.selectedEnd.ι H.selectedEnd.normal

theorem endMap_smooth (p : M) {x : SpaceModel} (hx : H.R < ‖x‖)
    (hp : H.selectedEnd.ι x ∈ (extChartAt STModel p).source) :
    ContDiffAt ℝ (1+1) (H.endMap p) x := by
  have ho : IsOpen {y : SpaceModel | H.selectedEnd.R₀ < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hi := H.selectedEnd.smooth.contMDiffAt (ho.mem_nhds (H.beyond_original_radius.trans hx))
  have he : ContMDiffAt STModel STModel ∞ (extChartAt STModel p) (H.selectedEnd.ι x) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hp)
  exact ((he.comp x hi).contDiffAt).of_le (by simp)

theorem endMetric_germ (p : M) {x : SpaceModel} (hx : H.R < ‖x‖)
    (hp : H.selectedEnd.ι x ∈ (extChartAt STModel p).source) :
    ∀ᶠ y in 𝓝 x, ∀ i j, H.endMetric y i j =
      immersionMetric (coordTensor H.g p) (H.endMap p) y (endUnitAxis i) (endUnitAxis j) := by
  have ho : IsOpen {y : SpaceModel | H.selectedEnd.R₀ < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hne := ho.eventually_mem (H.beyond_original_radius.trans hx)
  have hi := H.selectedEnd.smooth.contMDiffAt (ho.mem_nhds (H.beyond_original_radius.trans hx))
  filter_upwards [hne,hi.continuousAt.eventually ((isOpen_extChartAt_source p).eventually_mem hp)]
    with y hy hy'
  exact endH_read_in_chart H.g H.selectedEnd.ι p hy' (H.selectedEnd.smooth.contMDiffAt (ho.mem_nhds hy))

theorem endMetric_derivative (p : M) {x : SpaceModel} (hx : H.R < ‖x‖)
    (hp : H.selectedEnd.ι x ∈ (extChartAt STModel p).source) (d v w : SpaceModel) :
    immersionDM (coordTensor H.g p) (H.endMap p) x d v w =
      endMatrixPair (endMatrixDiff H.endMetric x d) v w := by
  have he := H.endMetric_germ p hx hp
  have hjet := actualMetricJetAt H.g H.g_smooth p _ ((extChartAt STModel p).map_source hp)
  have hd (i j : Ix3) : DifferentiableAt ℝ (fun y => H.endMetric y i j) x := by
    apply (immersionMetric_diff (j:=H.endMap p) hjet (H.endMap_smooth p hx hp)
      (endUnitAxis i) (endUnitAxis j)).congr_of_eventuallyEq
    exact he.mono fun _ h => h i j
  have heq : (fun y => immersionMetric (coordTensor H.g p) (H.endMap p) y v w) =ᶠ[𝓝 x]
      fun y => endMatrixPair (H.endMetric y) v w := by
    filter_upwards [he] with y hy
    have hh : H.endMetric y = fun i j => immersionMetric (coordTensor H.g p) (H.endMap p)
        y (endUnitAxis i) (endUnitAxis j) := funext fun i => funext fun j => hy i j
    rw [hh]
    exact (endMatrixPair_pullback (chartB (coordTensor H.g p) (H.endMap p y))
      (fderiv ℝ (H.endMap p) y) v w).symm
  rw [immersionDM,heq.fderiv_eq]
  exact endMatrixPair_deriv hd d v w

theorem endA_tangential (p : M) {x : SpaceModel} (hx : H.R < ‖x‖)
    (hp : H.selectedEnd.ι x ∈ (extChartAt STModel p).source) (w v : SpaceModel) :
    chartB (coordTensor H.g p) (H.endMap p x) (fderiv ℝ (H.endMap p) x w)
      (immersionA (coordTensor H.g p) (H.endMap p) x v) =
        endMatrixPair (endMatrixDiff H.endMetric x v) w v -
        endMatrixPair (endMatrixDiff H.endMetric x w) v v / 2 := by
  have hmem : H.endMap p x ∈ (extChartAt STModel p).target := (extChartAt STModel p).map_source hp
  obtain ⟨hg,hdet,hs⟩ := actualRegularWrittenMetric H.g H.g_smooth H.lorentz p
    (Subset.refl _) _ hmem
  rw [immersionA_koszul (j:=H.endMap p) hg hdet hs (H.endMap_smooth p hx hp),
    H.endMetric_derivative p hx hp,H.endMetric_derivative p hx hp]

end
end ClassificationInput
end EMClassification

open Set Function Filter
open scoped Manifold Topology ContDiff
namespace EMClassification
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def immersionSecond (G : Cov2) (j : E → SpaceTimeModel) (x : E) :
    E →L[ℝ] E →L[ℝ] SpaceTimeModel :=
  let J := fderiv ℝ j x
  fderiv ℝ (fderiv ℝ j) x + (((chartGamma G (j x)).comp J).flip.comp J).flip

theorem immersionSecond_apply (G : Cov2) (j : E → SpaceTimeModel) (x v w : E) :
    immersionSecond G j x v w =
      fderiv ℝ (fderiv ℝ j) x v w + chartGamma G (j x) (fderiv ℝ j x v) (fderiv ℝ j x w) :=
  rfl

theorem immersionSecond_diagonal (G : Cov2) (j : E → SpaceTimeModel) (x v : E) :
    immersionSecond G j x v v = immersionA G j x v := by
  rw [immersionSecond_apply,immersionA,chartGamma_geodesic,sub_neg_eq_add]

theorem embeddingAcceleration_eq {j : SpaceModel → SpaceTimeModel} {x : SpaceModel}
    (hj : ContDiffAt ℝ (1+1) j x) (G : Cov2) (i k : Ix3) (a : Ix4) :
    embeddingAcceleration G j x i k a =
      immersionSecond G j x (endUnitAxis i) (endUnitAxis k) a := by
  let D := (axisRead a).comp (ContinuousLinearMap.apply ℝ SpaceTimeModel (endUnitAxis k))
  have hd := hj.fderiv_right_succ.differentiableAt (by decide)
  have h : fderiv ℝ (fun X => embeddingVelocity j X k a) x (endUnitAxis i) =
      fderiv ℝ (fderiv ℝ j) x (endUnitAxis i) (endUnitAxis k) a :=
    congrArg (fun A : SpaceModel →L[ℝ] ℝ => A (endUnitAxis i))
      (D.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [immersionSecond_apply]
  exact congrArg₂ (fun r s : ℝ => r + s) h
    (chartGamma_coord G (j x) (fderiv ℝ j x (endUnitAxis i)) (fderiv ℝ j x (endUnitAxis k)) a).symm

theorem secondCoord_eq {j : SpaceModel → SpaceTimeModel} {x : SpaceModel}
    (hj : ContDiffAt ℝ (1+1) j x) (G : Cov2) (n : SpaceModel → SpaceTimeModel) (i k : Ix3) :
    secondCoord G j n x i k =
      -chartB G (j x) (n x) (immersionSecond G j x (endUnitAxis i) (endUnitAxis k)) := by
  simp only [secondCoord,chartB_eval,embeddingAcceleration_eq hj,mul_assoc]

theorem secondCoord_pair {j : SpaceModel → SpaceTimeModel} {x : SpaceModel}
    (hj : ContDiffAt ℝ (1+1) j x) (G : Cov2) (n : SpaceModel → SpaceTimeModel) (v : SpaceModel) :
    endMatrixPair (secondCoord G j n x) v v = -chartB G (j x) (n x) (immersionA G j x v) := by
  let P := immersionSecond G j x
  let L := -chartB G (j x) (n x)
  let B := (ContinuousLinearMap.compL ℝ SpaceModel SpaceTimeModel ℝ L).comp P
  have he : secondCoord G j n x = fun i k => B (endUnitAxis i) (endUnitAxis k) :=
    funext fun i => funext fun k => secondCoord_eq hj G n i k
  rw [he,endMatrixPair_read,← immersionSecond_diagonal]
  rfl

end
end EMClassification
#print axioms EMClassification.MetricJetAt.chartB_diff
#print axioms EMClassification.immersionMetric_diff
#print axioms EMClassification.immersionDM_expand
#print axioms EMClassification.immersionA_koszul
#print axioms EMClassification.endMatrixPair_read
#print axioms EMClassification.endMatrixPair_pullback
#print axioms EMClassification.endH_read_in_chart
#print axioms EMClassification.ClassificationInput.endMap_smooth
#print axioms EMClassification.ClassificationInput.endMetric_germ
#print axioms EMClassification.ClassificationInput.endMetric_derivative
#print axioms EMClassification.ClassificationInput.endA_tangential
#print axioms EMClassification.immersionSecond_apply
#print axioms EMClassification.immersionSecond_diagonal
#print axioms EMClassification.embeddingAcceleration_eq
#print axioms EMClassification.secondCoord_eq
#print axioms EMClassification.secondCoord_pair
