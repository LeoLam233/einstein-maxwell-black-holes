import TOD2_FORWARD_KN_ACTUAL_MATCHED_NONFLAT_OPTICAL_DEVELOPMENT_HAS_ORTHOGONAL_ASYMPTOTICS_FROM_ORIGINAL_H_ONLY_M21
import TOD2_FORWARD_KN_ACTUAL_HODGE_FIELD_AND_ASYMPTOTIC_DEVELOPMENT_USE_THE_VERY_SAME_NATIVE_CHART_M21
import TOD2_FORWARD_KN_ACTUAL_RAW_HARMONIC_TO_ROTATED_SPHERES_AVOIDS_THE_WHOLE_EXCLUDED_HORIZON_BALL_M21
import TOD2_FORWARD_KN_ACTUAL_ARBITRARY_NATIVE_EXTERIOR_REGISTRATION_SUPPLIES_ITS_OWN_SMOOTH_PHASE_CLOCK_M22
import TOD2_FORWARD_MP_ACTUAL_SINGLE_RAW_H_RECEIPT_AND_SPATIAL_MARK_FIX_EVERY_CHARGE_M15

/-! With no extra end, differential or registration assumptions, the
literal map of the original selected end, its physical F and Hodge D,
and an orthogonally marked round sphere belong to the same protected
KN exterior. The raw boost may be arbitrarily large. -/
namespace EMClassification.KNParameters
open Set Filter Function Metric KNConverse ConverseGlue MPCenters Tod3.Recovery Tod3.RestHarmonic Tod3.SpinClifford
open scoped Topology ContDiff Manifold NNReal BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_one_unmarked_physical_KN_match_fixes_all_raw_angular_fields_and_one_protected_orthogonal_sweep
    (H:ClassificationInput (M:=M) (S:=S)) (p:KNParameters) (α θ:ℝ) (matchKN:MatchesElectricKNAt H p α θ) :
    let P:=p.toPhysicalConverse
    let U:=knActualShiftedFourCartesianOpen P
    let q:=p.electric*Real.cos θ
    let s:=p.electric*Real.sin θ
    ∃(F:ChartDiffeo H.outside (U:Set E)) (B:MetricField M) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel)
      (T:SpaceModel→ℝ) (W:SpaceModel→SpaceModel) (R:ℝ),H.R≤R ∧ 0<R ∧ ActualDualOn H.outside H.g H.F B ∧
      (∀z:U,let u:=F.invFun z.val
        let J:=mfderiv STModel STModel F.invFun z.val
        ∀v w:E,H.g u (J v) (J w)=chartB (knActualCompactWrittenMetric P) z.val v w ∧
          H.F u (J v) (J w)=chartB (knActualCartesianWrittenFaraday P q s) z.val v w ∧
          B u (J v) (J w)=chartB (knActualCartesianWrittenFaraday P (-s) q) z.val v w) ∧
      (∀x,R<‖x‖→F.toFun (H.selectedEnd.ι x)=T x • eAxis 0+actualSphereHomotopySpatialInclusion (W x) ∧
        ContDiffAt ℝ ∞ T x ∧ ContDiffAt ℝ ∞ W x) ∧
      ∀r>R,∃K:Set SpaceModel,IsCompact K ∧ K⊆{y|outer P-P.M<‖y‖} ∧
        ∀t φ (j:unitInterval),let x:=r • angularDirection t φ
          A x+(j:ℝ) • (W x-A x)∈K := by
  intro P U q s
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  obtain ⟨D,⟨p₀,p₁,lip⟩,_,_⟩:=mp_actual_original_developing_spatial_mark_alone_determines_all_physical_charges H 0
  obtain ⟨C,F,B,e,R₀,S₀,c,dual,read,tar,c0,Ys,registered⟩:=
    p.kn_actual_one_native_exterior_chart_and_one_physical_dual_retain_the_source_ADM_radial_and_optical_registration H 0 D α θ matchKN
  let G:=restMassActualHarmonicSpatialForwardFromRaw D.m D.u
  let Y:=actualMatchedCartesianSpatialDevelopment H 0 D F∘e.symm
  let R₁:=max R₀ S₀
  have yc:ContDiffOn ℝ 2 Y {x|R₁<‖x‖}:=(Ys.of_le (by norm_num)).mono (fun x hx=>by
    rw [tar]
    exact (le_max_left R₀ S₀).trans_lt (show max R₀ S₀<‖x‖ from hx))
  obtain ⟨A,Ra,B₀,N,_,N0,aff⟩:=kn_actual_ADM_source_and_true_KN_target_already_force_the_original_asymptotic_isometry H 0 D P Y R₁ c c0 yc
    (fun x hx=>⟨(registered x ((le_max_right R₀ S₀).trans_lt hx)).2.2.1,(registered x ((le_max_right R₀ S₀).trans_lt hx)).2.2.2⟩)
  have E₀ (y:SpaceModel) (hy:Ra≤‖y‖):‖A.symm (Y y)-y‖≤N:=(aff y hy).2.2
  obtain ⟨R₂,R₂0,sweep⟩:=kn_actual_all_original_raw_spheres_have_one_compact_sweep_outside_the_whole_missing_KN_ball (outer P-P.M) A D.m D.u p₀ p₁ lip Y Ra N N0 E₀
  let gap₀:ℝ:=1-(p₀:ℝ)
  have gp:0<gap₀:=sub_pos.mpr (show (p₀:ℝ)<1 from p₁)
  let b:=‖normOriginalRestHarmonicSpatialDisplacement D.u 0‖
  let R:=max H.R (max R₂ ((S₀+b)/gap₀))
  have rH:H.R≤R:=le_max_left _ _
  have r₂:R₂≤R:=(le_max_left _ _).trans (le_max_right _ _)
  have reg (x:SpaceModel) (hx:R<‖x‖):actualSingleCoulombSpatialProjection (F.toFun (H.selectedEnd.ι x))=(Y∘G) x:=by
    have ty:(S₀+b)/gap₀<‖x‖:=((le_max_right _ _).trans (le_max_right _ _)).trans_lt hx
    have xl:=actual_recovery_solved_harmonic_forward_coercive_on_original_radius D.m D.u p₀ p₁ lip x
    change gap₀*‖x‖-b≤‖G x‖ at xl
    have g:S₀<‖G x‖:=by linarith only [xl,(div_lt_iff₀ gp).mp ty,mul_comm ‖x‖ gap₀]
    have v:=(registered (G x) g).1
    have eq:=(rest_mass_actual_original_and_harmonic_spatial_maps_both_exact D.a D.a0 D.m D.u D.A.inverseChart D.left D.right 0).1 x
    change restMassActualRawSpatialInverseFromHarmonic D.a D.a0 D.m D.A.inverseChart 0 (G x)=x at eq
    rw [eq] at v
    exact v
  obtain ⟨value,smooth⟩:=actual_any_original_native_chart_supplies_its_own_smooth_registered_clock_and_spatial_map H U F R rH (Y∘G) reg
  refine ⟨F,B,A,fun x=>(F.toFun (H.selectedEnd.ι x)) 0,Y∘G,R,rH,R₂0.trans_le r₂,dual,read,?_,?_⟩
  · exact fun x hx=>⟨value x hx,smooth x hx⟩
  · exact fun r hr=>sweep r (r₂.trans hr.le)

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.kn_actual_one_unmarked_physical_KN_match_fixes_all_raw_angular_fields_and_one_protected_orthogonal_sweep
