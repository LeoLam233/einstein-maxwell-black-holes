import CAUSAL_POSITIVE_AFFINE_PIECE_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_AMBIENT_PUSHUP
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

omit [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M] in
theorem the_same_genuine_causal_or_null_curve_on_a_closed_parameter_interval_gives_an_actual_ambient_causal_piece_on_every_nondegenerate_closed_subinterval
    (g:MetricField M)(V:(x:M)→TVec x)(c:ℝ→M) {a b:ℝ} (ha:0≤a) (ab:a<b)(hb:b≤1)
    (ct:ContinuousOn c (Icc (0:ℝ) 1)) (vel:∀t∈Ioo (0:ℝ) 1,MDifferentiableAt RModel STModel c t ∧ FutureCausal g V (c t) (velocity c t)):
    CausalPiece g V (c a) (c b):=by
  let a₀:=positiveAffineCut a b
  have co:Continuous a₀:=by unfold a₀ positiveAffineCut;fun_prop
  refine ⟨c ∘ a₀,?_,?_,ct.comp co.continuousOn (fun _ h=>positiveAffineCut_mem_closed ha ab.le hb h),?_⟩
  · simp [a₀,positiveAffineCut]
  · change c (a+(b-a)*1)=c b;exact congrArg c (by ring)
  · intro t ht
    have z:=vel (a₀ t) (positiveAffineCut_mem_open ha ab hb ht)
    have α:MDifferentiableAt RModel RModel a₀ t:=mdifferentiableAt_iff_differentiableAt.mpr (positiveAffineCut_hasDerivAt a b t).differentiableAt
    refine ⟨z.1.comp t α,?_⟩
    change FutureCausal g V (c (a₀ t)) (velocity (c ∘ positiveAffineCut a b) t)
    rw [velocity_positiveAffineCut c a b t z.1]
    obtain ⟨n,f⟩:=z.2
    have pos:=sub_pos.mpr ab
    constructor
    · simpa [map_smul,smul_eq_mul,mul_assoc] using mul_nonpos_of_nonneg_of_nonpos pos.le (mul_nonpos_of_nonneg_of_nonpos pos.le n)
    · simpa [map_smul,smul_eq_mul] using mul_neg_of_pos_of_neg pos f
end
end EMClassification
#print axioms EMClassification.the_same_genuine_causal_or_null_curve_on_a_closed_parameter_interval_gives_an_actual_ambient_causal_piece_on_every_nondegenerate_closed_subinterval
