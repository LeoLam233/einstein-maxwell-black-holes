import integration_tod3.SpinActualTheCompactFaceConsumesOnlyInwardFirstDerivativesOfTheTrueOriginalMaxwellAndSpinorFieldsWithNoExtensionAcrossTheReflection
import integration_tod3.SpinActualOneSidedPhysicalInteriorStokesAndTheFirstNormalJetAtTheTrueCompactC30RSeamImplyTheGlobalWeakSwitchedCurrentLaw
import integration_tod3.RestActualLapseStrictGlobal

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization SpinWeak RestHarmonic SwitchedFlux PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000

theorem actual_spin_a_true_original_normal_scalar_vanishing_linearly_to_the_face_extends_continuously_by_zero_without_any_reflected_Maxwell_field
    {M:Type*} [TopologicalSpace M] (U:Set M) (s N:M→ℝ) (sc:Continuous s) (side:U={x|0<s x})
    (within:ContinuousOn N U) (zero:∀x∉U,N x=0)
    (B:ℝ) (bn:0≤B) (bound:∀x∈U,s x≤2→|N x|≤B*s x):Continuous N:=by
  have openU:IsOpen U:=by rw [side];exact isOpen_lt continuous_const sc
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases ux:x∈U
  · exact within.continuousAt (openU.mem_nhds ux)
  have neg:s x≤0:=by simpa only [side,Set.mem_ofPred_eq,not_lt] using ux
  have atzero:N x=0:=zero x ux
  change Tendsto N (𝓝 x) (𝓝 (N x))
  rw [atzero]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have t:Continuous (fun y=>B*max (s y) 0):=continuous_const.mul (sc.max continuous_const)
  have lim:Tendsto (fun y=>B*max (s y) 0) (𝓝 x) (𝓝 0):=by
    have T : Tendsto (fun y=>B*max (s y) 0) (𝓝 x) (𝓝 (B*max (s x) 0)) :=
      (t.continuousAt (x:=x)).tendsto
    rwa [max_eq_right neg,mul_zero] at T
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim (Eventually.of_forall (fun _=>norm_nonneg _))
  filter_upwards [sc.continuousAt.eventually_lt_const (show s x<2 by linarith only [neg])] with y hy
  by_cases uy:y∈U
  · have p:0<s y:=by simpa only [side,Set.mem_ofPred_eq] using uy
    rw [max_eq_left p.le,Real.norm_eq_abs];exact bound y uy hy.le
  · rw [zero y uy,norm_zero];exact mul_nonneg bn (le_max_right _ _)

variable {M:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M] [T2Space M] [LocallyCompactSpace M]

theorem actual_spin_the_physical_normal_linear_face_price_and_original_interior_Stokes_produce_the_global_weak_identity_for_each_compact_test
    (s:M→ℝ) (sc:Continuous s) (ss:restActualSpatialWrittenSmooth A s) (U:Set M) (side:U={x|0<s x})
    (d:M→ℝ) (j:M→SpaceModel) (away:∀x∉U,d x=0 ∧ j x=0)
    (bulk:∀c:M→ℝ,restActualSpatialWrittenSmooth A c→HasCompactSupport c→Integrable (actualPiecewiseSwitchedWeightedAt (A:=A) d j c) A.volume)
    (interior:∀c:M→ℝ,restActualSpatialWrittenSmooth A c→HasCompactSupport c→tsupport c⊆U→(∫x,actualPiecewiseSwitchedWeightedAt (A:=A) d j c x ∂A.volume)=0)
    (normal:ContinuousOn (actualDoubleSwitchedPairing (A:=A) j s) U)
    (B:ℝ) (bn:0≤B) (bound:∀x∈U,s x≤2→|actualDoubleSwitchedPairing (A:=A) j s x|≤B*s x):
    ActualPhysicalCompactSwitchStokes (A:=A) d j:=by
  let _ : IsLocallyFiniteMeasure A.volume:=A.volume_locallyFinite
  let N:=actualDoubleSwitchedPairing (A:=A) j s
  have zero (x:M) (off:x∉U):N x=0:=by dsimp only [N,actualDoubleSwitchedPairing];rw [(away x off).2,map_zero]
  have nc:=actual_spin_a_true_original_normal_scalar_vanishing_linearly_to_the_face_extends_continuously_by_zero_without_any_reflected_Maxwell_field U s N sc side normal zero B bn bound
  refine actual_spin_the_C30R_selected_half_genuine_interior_weak_law_extends_across_its_compact_seam_using_the_true_tangent_Maxwell_and_vanishing_switch_slots s sc ss U side d j away interior ?_
  intro c cs ck
  have cc:=rest_mass_actual_written_lapse_continuous A c cs
  have ci:Integrable c A.volume:=cc.integrable_of_hasCompactSupport ck
  refine ⟨bulk c cs ck,(cc.mul nc).aestronglyMeasurable,fun x=>B*|c x|,ci.abs.const_mul B,fun x=>mul_nonneg bn (abs_nonneg _),?_⟩
  intro x sx lo
  have b:|N x|≤B*s x:=by
    by_cases u:x∈U
    · exact bound x u lo
    · rw [zero x u,abs_zero];exact mul_nonneg bn sx
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left b (abs_nonneg (c x))).trans_eq (by ring)
#print axioms actual_spin_a_true_original_normal_scalar_vanishing_linearly_to_the_face_extends_continuously_by_zero_without_any_reflected_Maxwell_field
#print axioms actual_spin_the_physical_normal_linear_face_price_and_original_interior_Stokes_produce_the_global_weak_identity_for_each_compact_test
end
end EMClassification.Tod3.SpinEnd
