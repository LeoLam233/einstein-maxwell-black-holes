import TOD2_FORWARD_KN_ACTUAL_THE_FOUR_PHYSICAL_CARTESIAN_TENSOR_COLUMNS_READ_THE_LITERAL_DIMENSIONFUL_LATITUDE_INVERSE_M26
import TOD2_FORWARD_KN_ACTUAL_ROTATED_DEVELOPED_ANNULUS_LABELS_GIVE_BOTH_EXACT_CARTESIAN_FACES_OF_THE_DIMENSIONFUL_RADIAL_MAP_M26
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_GLOBAL_SECTION_SELECTS_A_UNIQUE_KN_CLOCK_FROM_ITS_ENTIRE_STATIONARY_FLOW_M25
import TOD2_FORWARD_KN_ACTUAL_ANY_WHOLE_DEVELOPED_OPEN_DOMAIN_BECOMES_AN_ORIGINAL_SMOOTH_CHART_FROM_ITS_OWN_LOCAL_FULL_RANK_JETS_M25

/-! One real stationary chart on the whole original DOC is built
from the round orbit recovery, its specific native developing jets,
the genuine section clock and original ADM mass. Its target is the
actual full exterior of the dimensional KN model with parameters
(M,Ma,Mβ,0), not just a local nonpolar inverse and not a guessed
four-dimensional matching map. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric KNConverse ConverseGlue Tod4 RestHarmonic SpinClifford
open scoped ContDiff Topology Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
local notation "E" => SpaceTimeModel

theorem kn_actual_round_product_contains_the_very_same_original_global_radial_development
    {B:Type*} [TopologicalSpace B] (Y:B→SpaceModel) (c:SpaceModel) (d:ℝ) (d0:0≤d)
    (P:B≃ₜactualRecoveryLogRadiusInterval (actualRoundInnerRadius d)×GraphUnitSphere)
    (u:∀x,(P x).2.val=Real.exp (-(P x).1.val) • (Y x-c)):
    ∃Q:B≃ₜactualRecoveryRadialExterior c (actualRoundInnerRadius d),∀x,(Q x).val=Y x := by
  let R:=actualRecoveryRoundPolarHomeomorph c (actualRoundInnerRadius d) (actual_round_inner_radius_cases d d0).2.2
  refine ⟨P.trans R.symm,?_⟩
  intro x
  change c+Real.exp (P x).1.val • (P x).2.val=Y x
  rw [u,smul_smul,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
  abel

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_original_round_development_and_ADM_units_supply_the_entire_true_cartesian_chart_clock_and_Killing_generator
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (p₀:NNReal) (p1:p₀<1) (lip:LipschitzWith p₀ (normOriginalRestHarmonicSpatialDisplacement D.u))
    (M0:0<D.sameADMMass) (a β d:ℝ) (a0:0≤a) (d0:0≤d) (unit:d^2+a^2+β^2=1)
    (Y:OrbitSpace H.flow H.outside→SpaceModel) (c:SpaceModel) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel)
    (P:OrbitSpace H.flow H.outside≃ₜactualRecoveryLogRadiusInterval (actualRoundInnerRadius d)×GraphUnitSphere)
    (u:∀x,(P x).2.val=Real.exp (-(P x).1.val) • (Y x-c))
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sect:∀q,H.actualOrbitProjection (σ q)=q):
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    (∀x,∃ w:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) SpaceModel,x∈w.source ∧
      ContMDiffAt CutModel NativeSpaceModel ∞ w x ∧ ContMDiffAt NativeSpaceModel CutModel ∞ w.symm (w x) ∧
      ContDiffAt ℝ ∞ (Y∘w.symm) (w x) ∧ IsUnit (actualNativeSpatialJacobian (Y∘w.symm) (w x)).det)→
    ContMDiff CutModel STModel ∞ σ →
    let p:=knActualRoundParameters D.sameADMMass a β d M0 a0 unit
    let f:=knActualDevelopedLabelsToPhysicalCartesian D.sameADMMass (actualRoundLapseScale d) d c A
    NormalizesAtEnd H D.a⁻¹ ∧ ∃C:ChartDiffeo H.outside (knActualShiftedFourCartesianOpen p.toPhysicalConverse:Set E),
      (∀q t,C.toFun (H.flow.eval t (σ q).val)=restTimeWrittenSlice (D.a*t) (f (Y q))) ∧
      (∀x∈H.outside,mfderiv STModel STModel C.toFun x (D.a⁻¹ • H.T x)=eAxis 0) ∧
      ∀x∈H.outside,∀t:ℝ,C.toFun (H.flow.eval t x)=C.toFun x+(t/D.a⁻¹) • eAxis 0 := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro jets ss p f
  let m:=D.sameADMMass
  let k:=actualRoundLapseScale d
  have kp:0<k:=actual_round_lapse_scale_positive d
  let Ω:=actualRecoveryRadialExterior c (d/k)
  obtain ⟨Q,read⟩:=kn_actual_round_product_contains_the_very_same_original_global_radial_development Y c d d0 P u
  let o:OrbitSpace H.flow H.outside:=H.actualTailQuotient ⟨((max 1 H.R+1) • endUnitAxis 0),by
    have z:(0:ℝ)<max 1 H.R+1:=by linarith only [le_max_left (1:ℝ) H.R]
    rw [norm_smul,actual_recovery_end_axis_norm,mul_one,Real.norm_of_nonneg z.le]
    linarith only [le_max_right (1:ℝ) H.R]⟩
  obtain ⟨e,src,tar,ey,es,ei⟩:=kn_actual_genuine_whole_open_development_gets_a_native_full_diffeomorphism_from_its_orbit_jets
    Ω (actual_recovery_radial_exterior_open _ _) o Y Q read jets
  let tr:=knActualWholeRoundCartesianTransition m k d M0 kp d0 c A
  let e':=e.trans tr
  let O:=knActualShiftedFourCartesianOpen p.toPhysicalConverse
  obtain ⟨fs,gs⟩:=kn_actual_cone_to_KN_with_any_fixed_frame_has_mutual_smooth_maps_and_its_exact_true_radius m k d M0 kp d0 c A
  have ts:tr.source=Ω:=rfl
  have tt:tr.target={z|m*d<‖z‖}:=rfl
  have all (q:OrbitSpace H.flow H.outside):q∈e.source:=src.symm ▸ mem_univ q
  have src':e'.source=univ:=by
    ext q
    change (q∈e.source ∧ e q∈tr.source)↔q∈univ
    exact ⟨fun _=>mem_univ _,fun _=>⟨all q,ts.symm ▸ tar ▸ e.map_source (all q)⟩⟩
  have tar':e'.target={z|m*d<‖z‖}:=by
    ext z
    change (z∈tr.target ∧ tr.symm z∈e.target)↔z∈{z|m*d<‖z‖}
    exact ⟨fun h=>tt ▸ h.1,fun h=>⟨tt.symm ▸ h,tar.symm ▸ ts ▸ tr.map_target (tt.symm ▸ h)⟩⟩
  have ef:ContMDiffOn CutModel NativeSpaceModel ∞ e' e'.source:=by
    have td:ContMDiffOn NativeSpaceModel NativeSpaceModel ∞ tr tr.source:=
      contMDiffOn_iff_contDiffOn.mpr (fun z hz=>(fs z hz).2.2.2.contDiffWithinAt)
    exact td.comp (es.mono (fun _ hx=>hx.1)) (fun _ hx=>hx.2)
  have ed:ContMDiffOn NativeSpaceModel CutModel ∞ e'.symm e'.target:=by
    have td:ContMDiffOn NativeSpaceModel NativeSpaceModel ∞ tr.symm tr.target:=
      contMDiffOn_iff_contDiffOn.mpr (fun z hz=>(gs z hz).2.2.contDiffWithinAt)
    exact ei.comp (td.mono (fun _ hx=>hx.1)) (fun _ hx=>hx.2)
  have rg:outer p.toPhysicalConverse-p.toPhysicalConverse.M=m*d:=by
    rw [p.actual_converse_has_published_root,(kn_actual_reinstated_round_parameters_have_exact_unscaled_root_gap_and_original_admissible_spin m a β d M0 a0 d0 unit).1]
    change m+m*d-m=m*d
    ring
  have ot (z:E):restActualGraphProjection z∈e'.target ↔ z∈O:=by
    rw [tar']
    change m*d<‖restActualGraphProjection z‖ ↔ outer p.toPhysicalConverse-p.toPhysicalConverse.M<‖knActualCartesianSpatialCL z‖
    rw [rg,kn_actual_shifted_Cartesian_spatial_projection_is_published]
    rfl
  obtain ⟨time,C,_,flow,gen,trans⟩:=kn_actual_one_original_section_selects_its_whole_clock_on_the_same_physical_exterior
    H τ D p₀ p1 lip O e' src' ot σ sect ef ed ss
  refine ⟨time,C,?_,gen,trans⟩
  intro q t
  have sp:e' q=f (Y q):=congrArg f (ey q)
  rw [flow,sp]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_round_product_contains_the_very_same_original_global_radial_development
#print axioms EMClassification.Tod3.Recovery.kn_actual_original_round_development_and_ADM_units_supply_the_entire_true_cartesian_chart_clock_and_Killing_generator
