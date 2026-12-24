import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_RAW_KILLING_FLOW_INVERSE_CHART_RETURNS_ITS_OWN_PHYSICAL_QUOTIENT_AND_ALL_NORMALIZED_POLAR_GERMS_BEFORE_ANY_MODEL_MATCH_M39
import TOD2_FORWARD_KN_ACTUAL_THE_GLOBAL_NATIVE_SECTION_CLOCK_OF_THE_TRUE_KILLING_BACK_MAP_EQUALS_THE_MASS_TIMES_THE_POLAR_TIME_COORDINATE_WITH_ALL_TANGENT_SLOTS_M40

/-! No independently chosen four-chart is used for reading the cylinder: the inverse of the original rotating Cartesian construction is precisely the true Killing action on the *same*, unscaled developed section, on an entire neighborhood of each genuine polar event. The full time coefficient is M/a also when the stationary field is spacelike. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Metric Tod4 ChartCovariance SpinEnd SpinClifford RestHarmonic PairedGeometry KNConverse
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10500000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_true_inverse_Kerr_polar_chart_is_exactly_the_genuine_Killing_action_on_the_same_ADM_scaled_spatial_development_and_the_chosen_original_section_on_a_full_germ_of_each_interior_polar_event
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (P:KNConverse.Parameters) (d:ℝ) (mp:0<D.sameADMMass) (dn:0≤d) (pm:P.M=D.sameADMMass)
    (c:SpaceModel) (R:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (o:OrbitSpace H.flow H.outside)
    (Q:OrbitSpace H.flow H.outside≃ₜactualRecoveryRadialExterior (0:SpaceModel) (actualRoundInnerRadius d))
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel) (full:e.source=univ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (p N:OrbitSpace H.flow H.outside→ℝ) (source:∀q,0<p q ∧ 0<N q ∧ (p q)^2-(N q)^2=d^2 ∧
      dist (Q q).val 0=actualRoundLapseRadius d (p q) (N q))
    (y:E) (rd:d<axisRead 1 y-1) (angle:axisRead 2 y∈Ioo 0 Real.pi):
    let m:=D.sameADMMass
    let l:=m*actualRoundLapseScale d
    let f:=fun z:SpaceModel=>c+l • R (knActualDimensionlessConePolarVector d z)
    let raw:=knActualOriginalRawFlowAndRoundSection H τ D d 0 R.symm o Q σ
    let back:=raw∘knActualQToShiftedCartesian P∘knActualUnitPolarToNativeQ m
    let s:=fun z:SpaceModel=>(σ (e.symm (f z))).val
    (∀q,e q=c+l • (Q q).val) →
      back=ᶠ[𝓝 y](fun z:E=>H.flow.eval ((m/D.a)*z 0) (s (restActualGraphProjection z))) ∧
      ∀ᶠz in 𝓝 y,f (restActualGraphProjection z)∈e.target ∧
        H.actualOrbitProjection (knActualRawPolarSectionPointInDOC H D P d 0 R.symm o Q σ z)=e.symm (f (restActualGraphProjection z)) ∧
        p (e.symm (f (restActualGraphProjection z)))=axisRead 1 z-1 ∧
        N (e.symm (f (restActualGraphProjection z)))=knActualUnitRoundLapse d (axisRead 1 z):=by
  intro m l f raw back s marked
  let v:=knActualRawPolarSectionPointInDOC H D P d 0 R.symm o Q σ
  let q:=fun z:E=>H.actualOrbitProjection (v z)
  have phys:=kn_actual_the_true_original_flow_quotient_of_the_raw_inverse_polar_chart_gives_the_radial_lapse_and_developed_germs H D P d mp dn pm 0 R.symm o Q σ sec p N source y rd angle
  have label:∀ᶠz in 𝓝 y,f (restActualGraphProjection z)∈e.target ∧ q z=e.symm (f (restActualGraphProjection z)) ∧
        p (e.symm (f (restActualGraphProjection z)))=axisRead 1 z-1 ∧
        N (e.symm (f (restActualGraphProjection z)))=knActualUnitRoundLapse d (axisRead 1 z):=by
    filter_upwards [phys] with z hz
    have lz:(Q (q z)).val=0+R (knActualDimensionlessConePolarVector d (actualRecoveryTrueSpatialPart z)):=hz.2.2
    have sp:restActualGraphProjection z=actualRecoveryTrueSpatialPart z:=by apply PiLp.ext;intro i;rfl
    have eq:e (q z)=f (restActualGraphProjection z):=by
      rw [marked,lz,zero_add,sp]
    have hq:q z∈e.source:=full.symm ▸ mem_univ _
    have h₁:f (restActualGraphProjection z)∈e.target:=eq ▸ e.map_source hq
    have h₂:q z=e.symm (f (restActualGraphProjection z)):=by rw [←eq,e.left_inv hq]
    exact ⟨h₁,h₂,h₂ ▸ hz.1,h₂ ▸ hz.2.1⟩
  refine ⟨?_,label⟩
  filter_upwards [label] with z hz
  let pz:=knActualUnitPolarToNativeQ m z
  let nz:=knActualQToShiftedCartesian P pz
  let w:=knActualPhysicalCartesianToDevelopedLabels m (actualRoundLapseScale d) d 0 R.symm (restActualGraphProjection nz)
  let orb:=knActualGlobalRoundOrbitInverse o 0 (actualRoundInnerRadius d) Q w
  have base:q z=orb:=(kn_actual_the_physical_Killing_orbit_of_the_entire_normalized_polar_back_map_is_its_one_constructed_orbit H D P d 0 R.symm o Q σ sec z).2
  have clock:nz 0=m*z 0:=by
    have h₀:axisRead 0 nz=axisRead 0 pz:=by
      change (axisRead 0 pz)*(eAxis 0 0)+0=axisRead 0 pz
      simp [eAxis]
    change axisRead 0 nz=m*axisRead 0 z
    rw [h₀,show pz=_ from kn_actual_dimensionless_polar_chart_read m z];rfl
  change H.flow.eval (nz 0/D.a) (σ orb).val=H.flow.eval ((m/D.a)*z 0) (σ (e.symm (f (restActualGraphProjection z)))).val
  rw [clock,←base,hz.2.1,show m*z 0/D.a=(m/D.a)*z 0 by ring]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_true_inverse_Kerr_polar_chart_is_exactly_the_genuine_Killing_action_on_the_same_ADM_scaled_spatial_development_and_the_chosen_original_section_on_a_full_germ_of_each_interior_polar_event
