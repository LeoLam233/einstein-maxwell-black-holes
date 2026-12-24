import TOD6_HORIZON_GENERATOR_ACTUAL_TRANSPORT_RESCALE

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
open GeodesicPath

/-- Smooth simultaneous unit-time endpoint for the actual local
geodesic and the original vector parallel transported along it.
The reparametrization uses the exact launch velocity. -/
theorem generator_augmented_actual_unit_endpoint_smooth
    {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel 1 M]
    (g : MetricField M) (hg : SmoothTwoTensor g) (hL : LorentzSignature g) (p : M)
    {z : SpaceTimeModel} (hz : z ∈ (extChartAt STModel p).target) (K : SpaceTimeModel) :
    let G := coordTensor g p
    ∃ U : Set GeneratorTransportState, IsOpen U ∧ ((z,0),K) ∈ U ∧
      ∃ Ep : GeneratorTransportState → GeneratorTransportState,
        (∀ q ∈ U, ContDiffAt ℝ ∞ Ep q) ∧ Ep ((z,0),K) = ((z,0),K) ∧
        ∀ q ∈ U, ∃ c : ℝ → GeneratorTransportState, c 0 = q ∧ c 1 = Ep q ∧
          ∀ t ∈ Icc (0:ℝ) 1, (c t).1.1 ∈ (extChartAt STModel p).target ∧
            HasDerivAt c (generatorTransportVector G (c t)) t := by
  dsimp only
  obtain ⟨T,hT,O,hO,hzO,sol,hReg,hRest,hArc⟩ :=
    generator_augmented_transport_smooth_original_fixed_box g hg hL p hz K
  let a := generatorTransportScale T⁻¹
  let b := generatorTransportScale T
  let U := a ⁻¹' O
  let t₁ : TimeBox T := ⟨T,neg_le_self hT.le,le_rfl⟩
  let Ep := fun q => b (sol (a q) t₁)
  have hza : a ((z,0),K) = ((z,0),K) := by
    simp only [a,generator_transport_scale_apply,geodesicStateScale_apply,smul_zero]
  have hzb : b ((z,0),K) = ((z,0),K) := by
    simp only [b,generator_transport_scale_apply,geodesicStateScale_apply,smul_zero]
  refine ⟨U,hO.preimage a.continuous,?_,Ep,?_,?_,?_⟩
  · change a ((z,0),K) ∈ O
    rwa [hza]
  · intro q hq
    let ev : C(TimeBox T,GeneratorTransportState) →L[ℝ] GeneratorTransportState := evaluatePathCLM t₁
    have he : ContDiffAt ℝ ∞ (ev ∘ sol ∘ a) q :=
      ev.contDiff.contDiffAt.comp q ((hReg (a q) hq).comp q a.contDiff.contDiffAt)
    exact b.contDiff.contDiffAt.comp q he
  · change b (sol (a ((z,0),K)) t₁) = ((z,0),K)
    rw [hza,hRest,hzb]
  · intro q hq
    obtain ⟨c,h₀,hRead,hD⟩ := hArc (a q) hq
    let F := fun t => b (c (T*t))
    refine ⟨F,?_,?_,?_⟩
    · change b (c (T*0)) = q
      rw [mul_zero,h₀]
      exact generator_transport_scale_inv T hT.ne' q
    · change b (c (T*1)) = b (sol (a q) t₁)
      rw [mul_one]
      exact congrArg b (hRead t₁)
    · intro t ht
      have hTime : T*t ∈ Icc (-T) T := by
        refine ⟨(neg_nonpos.mpr hT.le).trans (mul_nonneg hT.le ht.1),?_⟩
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hT.le
      exact ⟨(hD _ hTime).1,generator_transport_rescaled_arc_at
        (coordTensor g p) c T t (hD _ hTime).2⟩

end
end EMClassification
#print axioms EMClassification.generator_augmented_actual_unit_endpoint_smooth