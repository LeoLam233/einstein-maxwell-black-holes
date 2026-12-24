import C30RSeatEndsOnItsActualMixedGaussianArmTheNullSheetAndTheFullSignedRadialRowGiveTheSamePhysicalPeriodicMetricFactorsWithoutUsingAFictitiousBifurcationPointR6
import C30RSeatEndsTheRealMixedEinsteinMaxwellConstraintsOfEachMissingOriginArmForceItsOwnNormalCurlToVanishAndGiveAllPeriodicRadialJetsOnTheSameSignedGaussianSourceR4
import TOD2_CORNER_GNC_ACTUAL_ADAPTED_NULL_SCREEN_FRAME
import DOC_ACTUAL_NULL_ENERGY_CORE_R2
open Set Filter Function Topology
open scoped Manifold ContDiff Topology
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod4 WedgeEdge
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- Positivity is a property of the written *physical* screen, not of a
second abstract transverse metric. Off or on the sheet, the radial
column is nonzero null and is orthogonal to the two angular columns. -/
theorem the_same_original_signed_Gaussian_room_has_its_actual_surface_gravity_normalization_and_strict_screen_positivity_without_postulating_an_auxiliary_angular_metric
    (H:ClassificationInput (M:=M) (S:=S))(Y:SpaceTimeModel→M)(T κ:ℝ)(W:Set SpaceTimeModel)
    (wo:IsOpen W)(seg:∀z∈W,MapsTo (gncActualRadialSegment z) (Icc (0:ℝ) 1) W)
    (time:∀z∈W,z+T • eAxis 0∈W):
    let g:=restMassActualNativeSpacetimeTensorPull Y H.g
    OriginalPeriodicGaussianRadialFactors g T W→
    (∀z∈W,(g z).det<0)→
    (∀z∈W,axisRead 1 z=0→chartPartial (fun x=>g x 0 0) z 1= -2*κ)→
    ActualKappaNormalizedGaussianMetric g κ T W:=by
  intro g factors det slope
  let f:=gncActualNormalizedRadialQuotient (fun z=>g z 0 0)
  let f₁:=gncActualNormalizedRadialQuotient (fun z=>f z+2*κ)
  let h₂:=gncActualNormalizedRadialQuotient (fun z=>g z 0 2)
  let h₃:=gncActualNormalizedRadialQuotient (fun z=>g z 0 3)
  let p:=fun z=>g z 2 2;let q:=fun z=>g z 2 3;let s:=fun z=>g z 3 3
  obtain ⟨fc,hc,kc,repr₀,edge,period⟩:=factors
  have smooth:ContDiffOn ℝ ∞ (fun z=>f z+2*κ) W:=fc.add contDiffOn_const
  have van(z)(hz:z∈W)(zr:axisRead 1 z=0):f z+2*κ=0:=by
    change gncActualNormalizedRadialQuotient _ z+2*κ=0
    rw [(edge z hz zr).1,slope z hz zr];ring
  have exactFactor(z)(hz:z∈W): -2*κ+axisRead 1 z*f₁ z=f z:=by
    have val:=gnc_actual_same_sheet_vanishing_gives_radial_factor _ W wo (smooth.of_le (by simp)) van z (seg z hz)
    change f z+2*κ=axisRead 1 z*f₁ z at val
    linarith
  have repr:EqOn (gncActualRadialMetric (fun z=> -2*κ+axisRead 1 z*f₁ z) h₂ h₃ p q s) g W:=by
    intro z hz
    calc
      _ = gncActualRadialMetric f h₂ h₃ p q s z :=by
        exact congrArg (fun k₀ : ℝ => gncMetricMat (axisRead 1 z*k₀) (axisRead 1 z*h₂ z) (axisRead 1 z*h₃ z) (p z) (q z) (s z)) (exactFactor z hz)
      _ = _ :=repr₀ hz
  refine ⟨gnc_actual_normalized_radial_quotient_smooth_in_same_room _ W W wo wo smooth seg,hc,kc,repr,?_,?_⟩
  · intro z hz
    let G:=gncMetricMat (axisRead 1 z*f z) (axisRead 1 z*h₂ z) (axisRead 1 z*h₃ z) (p z) (q z) (s z)
    have ge:G=g z:=repr₀ hz
    have detg:(g z).det= -gncScreenDet (p z) (q z) (s z):=by
      rw [←ge];exact gnc_actual_written_null_screen_metric_det _ _ _ _ _ _
    have pos:0<gncScreenDet (p z) (q z) (s z):=by have dd:=det z hz;rw [detg] at dd;linarith
    let E:=fun i:Ix4=>mfderiv STModel STModel Y z (eAxis i)
    have pair (i j:Ix4):H.g (Y z) (E i) (E j)=G i j:=congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A i j) ge.symm
    have null:H.g (Y z) (E 1) (E 1)=0:=pair 1 1
    have perp:H.g (Y z) (E 1) (E 2)=0:=pair 1 2
    have join:H.g (Y z) (E 1) (E 0)=1:=pair 1 0
    have nz:E 1≠0:=by intro eq;rw [eq,map_zero,zero_apply] at join;norm_num at join
    have nn:0≤p z:=actualLorentz_causalPerp_nonnegative H.g H.lorentz (Y z) (E 1) (E 2) nz null.le perp
    refine ⟨lt_of_le_of_ne nn ?_,pos⟩
    intro hz'
    change 0 = p z at hz'
    change 0<(p z)*(s z)-(q z)^2 at pos
    rw [←hz',zero_mul,zero_sub] at pos
    exact (not_lt_of_ge (sq_nonneg (q z))) (by linarith)
  · intro z hz
    have periodic:=gnc_actual_same_radial_factor_is_periodic (fun z=>f z+2*κ) W wo smooth T time (fun x hx=>congrArg (fun a:ℝ=>a+2*κ) (period x hx).1) seg
    exact ⟨periodic z hz,(period z hz).2⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_original_signed_Gaussian_room_has_its_actual_surface_gravity_normalization_and_strict_screen_positivity_without_postulating_an_auxiliary_angular_metric
