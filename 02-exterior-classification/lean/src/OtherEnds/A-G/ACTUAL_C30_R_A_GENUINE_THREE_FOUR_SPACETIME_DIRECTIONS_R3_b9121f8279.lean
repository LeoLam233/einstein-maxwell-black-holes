import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_TRANSVERSE_PLANE_FINRANK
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

theorem a_codimension_one_immersed_null_chart_agrees_with_the_kernel_of_its_physical_null_pairing_and_one_true_transverse_vector_completes_its_actual_columns
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
    (L:E→L[ℝ]SpaceTimeModel)(f:SpaceTimeModel→L[ℝ]ℝ)(n:SpaceTimeModel)
    (inj:Injective L)(rank:Module.finrank ℝ (E×ℝ)=Module.finrank ℝ SpaceTimeModel)
    (kill:∀u:E,f (L u)=0)(nz:f n≠0):
    (∀v:SpaceTimeModel,∃u:E,∃a:ℝ,v=L u+a • n) ∧
    ∀v:SpaceTimeModel,f v=0↔∃u:E,L u=v:=by
  let A:E×ℝ→ₗ[ℝ]SpaceTimeModel:=L.toLinearMap.coprod (LinearMap.toSpanSingleton ℝ SpaceTimeModel n)
  have clearKer(z:E×ℝ)(h:A z=0):z=0:=by
    obtain ⟨u,a⟩:=z
    change L u+a • n=0 at h
    have k:=congrArg f h
    rw [map_add,map_smul,kill,zero_add,map_zero,smul_eq_mul] at k
    have az:a=0:=(mul_eq_zero.mp k).resolve_right nz
    rw [az,zero_smul,add_zero] at h
    exact Prod.ext (inj (h.trans (map_zero L).symm)) az
  have one:Injective A:=(injective_iff_map_eq_zero _).mpr clearKer
  have onto:Surjective A:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=A) rank).mp one
  have all(v:SpaceTimeModel):∃u:E,∃a:ℝ,v=L u+a • n:=by
    obtain ⟨⟨u,a⟩,e⟩:=onto v
    exact ⟨u,a,e.symm⟩
  refine ⟨all,?_⟩
  intro v
  constructor
  · intro k
    obtain ⟨u,a,eq⟩:=all v
    rw [eq,map_add,map_smul,kill,zero_add,smul_eq_mul] at k
    have h:a=0:=(mul_eq_zero.mp k).resolve_right nz
    rw [h,zero_smul,add_zero] at eq
    exact ⟨u,eq.symm⟩
  · rintro ⟨u,rfl⟩;exact kill u
end
end EMClassification
#print axioms EMClassification.a_codimension_one_immersed_null_chart_agrees_with_the_kernel_of_its_physical_null_pairing_and_one_true_transverse_vector_completes_its_actual_columns
