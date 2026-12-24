import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem in_a_full_true_ordinary_null_sheet_chart_the_scalar_nonaffinity_of_its_own_clock_is_the_ratio_of_the_two_physical_transverse_pairings_and_is_not_an_independent_input
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G:Cov2)(j:E→SpaceTimeModel)(x w:E)(n:SpaceTimeModel)
    (smooth:ContDiffAt ℝ (1+1) j x) (hg:MetricJetAt G (j x))(det:(G (j x)).det≠0)
    (sy:∀a b,chartB G (j x) a b=chartB G (j x) b a)
    (nondeg:∀v:SpaceTimeModel,(∀u:SpaceTimeModel,chartB G (j x) u v=0)→v=0)
    (full:∀v:SpaceTimeModel,∃u:E,∃a:ℝ,v=fderiv ℝ j x u+a • n)
    (nz:fderiv ℝ j x w≠0)
    (rad:∀ᶠ y in 𝓝 x,∀u:E,immersionMetric G j y u w=0):
    let B:=chartB G (j x);let k:=fderiv ℝ j x w;let a:=immersionA G j x w
    B n k≠0 ∧ a=(B n a/B n k) • k:=by
  intro B k a
  have tangent(u:E):B (fderiv ℝ j x u) k=0:=rad.self_of_nhds u
  have nonzero:B n k≠0:=by
    intro h
    apply nz
    apply nondeg k
    intro v
    obtain ⟨u,b,rfl⟩:=full v
    change B (fderiv ℝ j x u+b • n) k=0
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,tangent,h,mul_zero,add_zero]
  have d(v u:E):immersionDM G j x v u w=0:=by
    have eq:(fun y=>immersionMetric G j y u w)=ᶠ[𝓝 x](fun _:E=>(0:ℝ)):=rad.mono (fun _ h=>h u)
    change fderiv ℝ (fun y=>immersionMetric G j y u w) x v=0
    rw [eq.fderiv_eq];simp
  have ann(u:E):B (fderiv ℝ j x u) a=0:=by
    change chartB G (j x) (fderiv ℝ j x u) (immersionA G j x w)=0
    rw [immersionA_koszul hg det sy smooth u w,d w u,d u w];norm_num
  refine ⟨nonzero,sub_eq_zero.mp (nondeg _ ?_)⟩
  intro v
  obtain ⟨u,b,rfl⟩:=full v
  change B (fderiv ℝ j x u+b • n) (a-(B n a/B n k) • k)=0
  simp only [map_add,map_sub,map_smul,add_apply,smul_apply,smul_eq_mul,ann,tangent]
  field_simp [nonzero]; ring
end
end EMClassification
#print axioms EMClassification.in_a_full_true_ordinary_null_sheet_chart_the_scalar_nonaffinity_of_its_own_clock_is_the_ratio_of_the_two_physical_transverse_pairings_and_is_not_an_independent_input
