import GEODESIC_ACTUAL_WRITTEN_CHRISTOFFEL_REGULARITY_R2
import GEODESIC_NORMAL_ALGEBRA_JETS_R6
import Mathlib.Analysis.Calculus.Deriv.Mul
import GEODESIC_ACTUAL_ACCELERATION_LOWERED_R2
import Mathlib.Analysis.Calculus.Deriv.Prod

open Set Filter
open scoped Manifold Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

abbrev ChartBilinear := SpaceTimeModel →L[ℝ] SpaceTimeModel →L[ℝ] ℝ
def axisRead (i : Ix4) : SpaceTimeModel →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Ix4 => ℝ) i

/-- The bilinear form with the exact entries of the Einstein--Maxwell
coordinate tensor. No unrelated smooth extension is used. -/
def chartB (G : Cov2) (x : SpaceTimeModel) : ChartBilinear :=
  ∑ i, ∑ j, G x i j • (axisRead i).smulRight (axisRead j)

theorem chartB_eval (G : Cov2) (x u v : SpaceTimeModel) :
    chartB G x u v = ∑ i, ∑ j, G x i j * (u i * v j) := by
  simp only [chartB,sum_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  rfl

theorem chartB_axes (G : Cov2) (x : SpaceTimeModel) (i j : Ix4) :
    chartB G x (eAxis i) (eAxis j) = G x i j := by
  rw [chartB_eval]
  have he (a b : Ix4) : eAxis a b = if b = a then 1 else 0 := rfl
  simp only [he,mul_ite,mul_zero,mul_one]
  simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

theorem chartB_physical (g : MetricField M) (p : M) (x u v : SpaceTimeModel) :
    let e := extChartAt STModel p
    let J := mfderiv STModel STModel e.symm x
    chartB (coordTensor g p) x u v = g (e.symm x) (J u) (J v) := by
  let e := extChartAt STModel p
  let J : SpaceTimeModel →L[ℝ] TVec (e.symm x) := mfderiv STModel STModel e.symm x
  change chartB (coordTensor g p) x u v = g (e.symm x) (J u) (J v)
  rw [← sum_smul_eAxis u,← sum_smul_eAxis v]
  simp only [map_sum,map_smul,sum_apply,
    smul_apply,chartB_axes]
  rfl

theorem actualMetric_symmetry (g : MetricField M) (hL : LorentzSignature g)
    (x : M) (u v : TVec x) : g x u v = g x v u := by
  obtain ⟨L,h⟩ := hL x
  rw [h u v,h v u]
  rw [mul_comm (L u 0) (L v 0)]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem chartB_symm (g : MetricField M) (hL : LorentzSignature g)
    (p : M) (x u v : SpaceTimeModel) :
    chartB (coordTensor g p) x u v = chartB (coordTensor g p) x v u := by
  rw [chartB_physical,chartB_physical]
  exact actualMetric_symmetry g hL _ _ _

/-- Written directional derivative in the metric slot. -/
def chartDB (G : Cov2) (x w u v : SpaceTimeModel) : ℝ :=
  ∑ i, ∑ j, fderiv ℝ (fun y => G y i j) x w * (u i * v j)

def MetricJetAt (G : Cov2) (x : SpaceTimeModel) : Prop :=
  ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x

theorem actualMetricJetAt (g : MetricField M) (hg : SmoothTwoTensor g) (p : M)
    (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target) :
    MetricJetAt (coordTensor g p) x := by
  intro i j
  exact ((actualWrittenMetric_coefficient_contDiffOn g hg p i j).contDiffAt
    ((isOpen_extChartAt_target p).mem_nhds hx)).differentiableAt (by simp)

theorem chartDB_sum (G : Cov2) (x w u v : SpaceTimeModel) :
    chartDB G x w u v = ∑ i, ∑ j, ∑ k,
      w k * (chartPartial (fun y => G y i j) x k * u i * v j) := by
  unfold chartDB
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let D := fderiv ℝ (fun y => G y i j) x
  have hw : D w = ∑ k, w k * D (eAxis k) := by
    calc
      _ = D (∑ k, w k • eAxis k) := congrArg D (sum_smul_eAxis w).symm
      _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]
  change D w * (u i * v j) = ∑ k, w k * (D (eAxis k) * u i * v j)
  rw [hw, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- The three terms in the derivative, proved coefficient by
coefficient for the actual chart and its two moving arguments. -/
theorem chartB_along (G : Cov2) (x u v : ℝ → SpaceTimeModel)
    {dx du dv : SpaceTimeModel} {t : ℝ} (hB : MetricJetAt G (x t))
    (hx : HasDerivAt x dx t) (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun r => chartB G (x r) (u r) (v r))
      (chartDB G (x t) dx (u t) (v t) +
        chartB G (x t) du (v t) + chartB G (x t) (u t) dv) t := by
  simp only [chartB_eval,chartDB,← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have h0 : HasDerivAt (fun r => G (x r) i j)
      (fderiv ℝ (fun y => G y i j) (x t) dx) t :=
    (hB i j).hasFDerivAt.comp_hasDerivAt_of_eq t hx rfl
  have hu' : HasDerivAt (fun r => u r i) (du i) t :=
    (axisRead i).hasFDerivAt.comp_hasDerivAt t hu
  have hv' : HasDerivAt (fun r => v r j) (dv j) t :=
    (axisRead j).hasFDerivAt.comp_hasDerivAt t hv
  have h := h0.mul (hu'.mul hv')
  simp only [Pi.mul_apply,mul_add] at h
  rw [add_assoc]
  exact h

end
end EMClassification

open Set Filter
open scoped Manifold Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

theorem chartDB_rows (G : Cov2) (x w u v : SpaceTimeModel) :
    chartDB G x w u v = ∑ k, w k * ∑ i, ∑ j,
      chartPartial (fun y => G y i j) x k * u i * v j := by
  rw [chartDB_sum]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

/-- The geodesic acceleration is paired against an *arbitrary* vector w.
No assumptions on w or the causal character of the velocity are used. -/
theorem chartB_acceleration (G : Cov2) (x v w : SpaceTimeModel)
    (hdet : (G x).det ≠ 0) :
    chartB G x w (geodesicField G (x,v)).2 =
      chartDB G x w v v / 2 - chartDB G x v w v := by
  have aux :
      chartDB G x v w v = ∑ r, w r * ∑ i, ∑ j,
        chartPartial (fun y => G y r j) x i * v i * v j := by
    rw [chartDB_rows]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [aux,chartDB_rows,chartB_eval,Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  let a := (geodesicField G (x,v)).2
  calc
    (∑ i, G x r i * (w r * a i)) = w r * (∑ i, G x r i * a i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      unfold a
      rw [geodesicField_lowered G x v hdet r]
      ring

/-- All three hypotheses are derived below on the original chart. -/
def RegularWrittenMetric (G : Cov2) (O : Set SpaceTimeModel) : Prop :=
  ∀ x ∈ O, MetricJetAt G x ∧ (G x).det ≠ 0 ∧
    ∀ u v : SpaceTimeModel, chartB G x u v = chartB G x v u

theorem actualRegularWrittenMetric {M : Type*} [TopologicalSpace M]
    [ChartedSpace SpaceTimeModel M] [IsManifold STModel 1 M]
    (g : MetricField M) (hg : SmoothTwoTensor g) (hL : LorentzSignature g)
    (p : M) {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target) :
    RegularWrittenMetric (coordTensor g p) O :=
  fun x hx => ⟨actualMetricJetAt g hg p x (ho hx),actualWrittenMetric_det_ne_zero g hL p x
    (ho hx),chartB_symm g hL p x⟩

variable {G : Cov2} {O : Set SpaceTimeModel}
  {I : Set ℝ} {c : ℝ → GeodesicState} {t : ℝ}

theorem TrueGeodesicArc.position_jet (hc : TrueGeodesicArc G O c I) (ht : t ∈ I) :
    HasDerivAt (fun r => (c r).1) (c t).2 t :=
  (ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel).hasFDerivAt.comp_hasDerivAt t
    (hc t ht).2

theorem TrueGeodesicArc.velocity_jet (hc : TrueGeodesicArc G O c I) (ht : t ∈ I) :
    HasDerivAt (fun r => (c r).2) (geodesicField G (c t)).2 t :=
  (ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel).hasFDerivAt.comp_hasDerivAt t
    (hc t ht).2

/-- The one-slot first variation of a real geodesic, valid for any
differentiable vector field along it. -/
theorem TrueGeodesicArc.pairing_jet (hc : TrueGeodesicArc G O c I)
    (hg : RegularWrittenMetric G O) (ht : t ∈ I)
    {Y : ℝ → SpaceTimeModel} {dY : SpaceTimeModel} (hY : HasDerivAt Y dY t) :
    HasDerivAt (fun r => chartB G (c r).1 (Y r) (c r).2)
      (chartDB G (c t).1 (Y t) (c t).2 (c t).2 / 2 +
        chartB G (c t).1 dY (c t).2) t := by
  obtain ⟨hjet,hdet,_⟩ := hg _ (hc t ht).1
  have h := chartB_along G _ _ _ hjet (hc.position_jet ht) hY (hc.velocity_jet ht)
  have ha : chartB G (c t).1 (Y t) (geodesicField G (c t)).2 =
      chartDB G (c t).1 (Y t) (c t).2 (c t).2 / 2 -
        chartDB G (c t).1 (c t).2 (Y t) (c t).2 :=
    chartB_acceleration G (c t).1 (c t).2 _ hdet
  rw [ha] at h
  convert h using 1
  ring

theorem TrueGeodesicArc.energy_jet (hc : TrueGeodesicArc G O c I)
    (hg : RegularWrittenMetric G O) (ht : t ∈ I) :
    HasDerivAt (fun r => chartB G (c r).1 (c r).2 (c r).2) 0 t := by
  obtain ⟨_,hdet,hsymm⟩ := hg _ (hc t ht).1
  have h := hc.pairing_jet hg ht (hc.velocity_jet ht)
  have ha : chartB G (c t).1 (c t).2 (geodesicField G (c t)).2 =
      chartDB G (c t).1 (c t).2 (c t).2 (c t).2 / 2 -
        chartDB G (c t).1 (c t).2 (c t).2 (c t).2 :=
    chartB_acceleration G (c t).1 (c t).2 _ hdet
  rw [hsymm (geodesicField G (c t)).2 (c t).2,ha] at h
  convert h using 1
  ring

theorem TrueGeodesicArc.energy (hc : TrueGeodesicArc G O c (Icc (-1) 1))
    (hg : RegularWrittenMetric G O) (ht : t ∈ Icc (0:ℝ) 1) :
    chartB G (c t).1 (c t).2 (c t).2 = chartB G (c 0).1 (c 0).2 (c 0).2 := by
  rcases ht.1.eq_or_lt with h|h
  · rw [←h]
  let F := fun r => chartB G (c r).1 (c r).2 (c r).2
  have hF (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) : HasDerivAt F 0 s :=
    hc.energy_jet hg (Icc_subset_Icc (by norm_num) ht.2 hs)
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope F h
    (fun s hs => (hF s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hF s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
  rw [(hF s (Ioo_subset_Icc_self hs)).deriv,sub_zero] at he
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right h.ne')

end
end EMClassification
#print axioms EMClassification.chartB_eval
#print axioms EMClassification.chartB_axes
#print axioms EMClassification.chartB_physical
#print axioms EMClassification.chartB_symm
#print axioms EMClassification.actualMetricJetAt
#print axioms EMClassification.chartDB_sum
#print axioms EMClassification.chartB_along
#print axioms EMClassification.chartDB_rows
#print axioms EMClassification.chartB_acceleration
#print axioms EMClassification.actualRegularWrittenMetric
#print axioms EMClassification.TrueGeodesicArc.pairing_jet
#print axioms EMClassification.TrueGeodesicArc.energy_jet
#print axioms EMClassification.TrueGeodesicArc.energy
