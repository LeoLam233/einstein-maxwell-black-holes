import TOD4_S1_ACTUAL_TEMPORAL_TRUE_AUXILIARY_EXP_LOCAL_SMOOTHER_R3
import TOD4_S1_ACTUAL_TEMPORAL_TRUE_PARALLEL_RADIAL_MEASURE_R2
import integration_tod3.StationaryActualGenericChartMetric

open Set Filter Function MeasureTheory Metric
open EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The true auxiliary Exp average only needs a density smooth on
the same physical native chart. Extend that density by a base
cutoff to use the existing kernel theorem, then read back the
identical density and the identical rough value near each point. -/
theorem actualS1_native_auxiliary_exponential_smooths_same_locally_written_density
    (g : Cov2) (O : Set SpaceTimeModel) (Oo : IsOpen O) (q : SpaceTimeModel) (qO : q∈O)
    (GS : ∀ i j,ContDiffOn ℝ ∞ (fun x=>g x i j) O)
    (det : ∀ x∈O,(g x).det≠0) :
    ∃ (A : ActualChartIVP g O q) (U : Set SpaceTimeModel) (ε : ℝ),
      IsOpen U ∧ q∈U ∧ 0<ε ∧
      ∀ (ρ : GeodesicState→ℝ),ContDiffOn ℝ ∞ ρ (U×ˢuniv)→
         (∀ x∈U,∀ v : SpaceTimeModel,ε<‖v‖→ρ (x,v)=0)→
      ∀ (f : SpaceTimeModel→ℝ),Measurable f→∀ M : ℝ,
        (∀ y,0≤f y)→(∀ y,f y≤M)→
        ContDiffOn ℝ ∞ (fun x=>∫ v,ρ (x,v)*f (A.exp (x,v))) U := by
  obtain ⟨A,U,ε,Uo,qU,ε0,H⟩ :=
    actualS1_true_auxiliary_exp_produces_original_local_Borel_smoother g O Oo q qO GS det
  refine ⟨A,U,ε,Uo,qU,ε0,?_⟩
  intro ρ R sup f F m F0 FM x X
  obtain ⟨r,r0,rU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Uo.mem_nhds X)
  let b : ContDiffBump x := ⟨r/2,r,half_pos r0,half_lt_self r0⟩
  let φ : GeodesicState→ℝ := fun v=>b v.1*ρ v
  have br : ∀ z∉U,b z=0 := by
    intro z Z
    apply b.zero_of_le_dist
    change r≤dist z x
    exact le_of_lt (lt_of_not_ge (fun h=>Z (rU (mem_closedBall.mpr h))))
  have φS : ContDiff ℝ ∞ φ := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases Z : z.1∈U
    · exact (b.contDiff.contDiffAt.comp z contDiff_fst.contDiffAt).mul
        (R.contDiffAt ((Uo.prod isOpen_univ).mem_nhds ⟨Z,mem_univ _⟩))
    · have N : z.1∉closedBall x r := fun H=>Z (rU H)
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [(continuous_fst : Continuous (Prod.fst : GeodesicState→SpaceTimeModel)).continuousAt.tendsto.eventually
        (isClosed_closedBall.isOpen_compl.eventually_mem N)] with y Y
      have B0 : b y.1=0 := b.zero_of_le_dist
        (le_of_lt (lt_of_not_ge (fun h=>Y (mem_closedBall.mpr h))))
      simp only [φ,B0,zero_mul]
  have K := H φ φS (fun z Z v V=>by simp only [φ,sup z Z v V,mul_zero]) f F m F0 FM
  have near : (fun y=>∫ v,ρ (y,v)*f (A.exp (y,v))) =ᶠ[𝓝 x]
      fun y=>∫ v,φ (y,v)*f (A.exp (y,v)) := by
    filter_upwards [closedBall_mem_nhds x b.rIn_pos] with z Z
    have B1 : b z=1 := b.one_of_mem_closedBall Z
    simp only [φ,B1,one_mul]
  exact ((K.contDiffAt (Uo.mem_nhds X)).congr_of_eventuallyEq near).contDiffWithinAt

theorem actualS1_original_metric_radial_density_smooth_in_same_chart
    (g : Cov2) (U : Set SpaceTimeModel) (Uo : IsOpen U)
    (gs : ∀ i j,ContDiffOn ℝ ∞ (fun x=>g x i j) U)
    (gd : ∀ x∈U,(g x).det≠0)
    (ψ : ℝ→ℝ) (ψs : ContDiff ℝ ∞ ψ) :
    ContDiffOn ℝ ∞ (actualS1MetricRadialDensity g ψ) (U×ˢuniv) := by
  have hD : ContDiffOn ℝ ∞ (fun x=>(g x).det) U := actualMatrix_det_contDiffOn U g gs
  have HA : ContDiffOn ℝ ∞ (fun x=>|(g x).det|) U := by
    intro x X
    have D := hD.contDiffAt (Uo.mem_nhds X)
    by_cases H : 0<(g x).det
    · apply (D.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [D.continuousAt.eventually (Ioi_mem_nhds H)] with y Y
      exact abs_of_pos Y
    · have N : (g x).det<0 := lt_of_le_of_ne (le_of_not_gt H) (gd x X)
      apply (D.neg.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [D.continuousAt.eventually (Iio_mem_nhds N)] with y Y
      exact abs_of_neg Y
  have HS := HA.sqrt (fun x X=>abs_ne_zero.mpr (gd x X))
  have HG := (actual_chartMetricCLM_smooth g U gs).comp contDiff_fst.contDiffOn
    (fun z (Z : z∈U×ˢ(univ : Set SpaceTimeModel))=>Z.1)
  have F := (HG.clm_apply contDiff_snd.contDiffOn).clm_apply contDiff_snd.contDiffOn
  exact (HS.comp contDiff_fst.contDiffOn (fun _ Z=>Z.1)).mul (ψs.comp_contDiffOn F)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_native_auxiliary_exponential_smooths_same_locally_written_density
#print axioms EMClassification.Tod4.actualS1_original_metric_radial_density_smooth_in_same_chart