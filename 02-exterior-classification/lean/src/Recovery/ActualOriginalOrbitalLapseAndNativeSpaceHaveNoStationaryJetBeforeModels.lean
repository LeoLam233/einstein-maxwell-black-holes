import integration_tod3.RecoveryActualOriginalTimeNormalizationBeforeAnyStaticDevelopment

/-! Basic functions on the original orbit, including the lapse and
the chart used to write its native physical metric, have no time leg.
This uses the actual flow and holds before solving the static case. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {M S V:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M]
  [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem actual_recovery_every_basic_orbit_read_has_zero_genuine_Killing_derivative
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (f:OrbitSpace H.flow H.outside→V) (w:V) (z:H.actualOutsideOpen) (α:ℝ) :
    let v:=actualRecoveryExtendDOC H w (f ∘ H.actualOrbitProjection)
    (mfderiv STModel 𝓘(ℝ,V) v z.val:TVec z.val→L[ℝ]V) (α • H.T z.val)=0 := by
  intro v
  let x:=z.val
  let c:=fun t:ℝ=>H.flow.eval t x
  let j:TVec x→L[ℝ]V:=mfderiv STModel 𝓘(ℝ,V) v x
  change j (α • H.T x)=0
  by_cases hf:MDifferentiableAt STModel 𝓘(ℝ,V) v x
  · have zero:c 0=x:=H.flow.zero x
    have dc:MDifferentiableAt RModel STModel c 0:=(H.complete_generator x).1.contMDiffAt.mdifferentiableAt (by simp)
    have hc:MDifferentiableAt STModel 𝓘(ℝ,V) v (c 0):=zero.symm ▸ hf
    have dt:fderiv ℝ (v ∘ c) 0 1=j (H.T x):=by
      rw [←mfderiv_eq_fderiv,mfderiv_comp 0 hc dc]
      change mfderiv STModel 𝓘(ℝ,V) v (c 0) (velocity c 0)=_
      rw [(H.complete_generator x).2 0,zero,H.flow.zero]
      rfl
    have eq:v ∘ c=(fun _:ℝ=>v x):=funext fun t=>by
      obtain ⟨y,yt,ye,_⟩:=actual_recovery_same_original_flow_translates_the_physical_section_clock_and_keeps_its_orbit H D σ z t
      change v (H.flow.eval t z.val)=v z.val
      rw [←yt]
      change actualRecoveryExtendDOC H w _ y.val=actualRecoveryExtendDOC H w _ z.val
      rw [actual_recovery_extended_DOC_read_on_its_physical_source H _ _ y,actual_recovery_extended_DOC_read_on_its_physical_source H _ _ z]
      exact congrArg f ye
    have h0:j (H.T x)=0:=by rw [←dt,eq];simp
    rw [j.map_smul,h0,smul_zero]
  · change (mfderiv STModel 𝓘(ℝ,V) v x:TVec x→L[ℝ]V) (α • H.T x)=0
    rw [mfderiv_zero_of_not_mdifferentiableAt hf];rfl

theorem actual_recovery_original_lapse_and_each_native_orbit_chart_annihilate_original_T
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (A:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside))
    (u:OrbitSpace H.flow H.outside→ℝ) (z:H.actualOutsideOpen) (q:OrbitSpace H.flow H.outside) (α:ℝ) :
    (mfderiv STModel RModel (actualRecoveryOriginalOrbitLapse H u) z.val:TVec z.val→L[ℝ]ℝ) (α • H.T z.val)=0 ∧
    (mfderiv STModel NativeSpaceModel (actualRecoveryOriginalNativeOrbitRead H A q) z.val:TVec z.val→L[ℝ]SpaceModel) (α • H.T z.val)=0 :=
  ⟨actual_recovery_every_basic_orbit_read_has_zero_genuine_Killing_derivative H D σ (fun b=>Real.exp (u b)) 1 z α,
   actual_recovery_every_basic_orbit_read_has_zero_genuine_Killing_derivative H D σ (A.chart q) 0 z α⟩

#print axioms actual_recovery_every_basic_orbit_read_has_zero_genuine_Killing_derivative
#print axioms actual_recovery_original_lapse_and_each_native_orbit_chart_annihilate_original_T
end
end EMClassification.Tod3.Recovery