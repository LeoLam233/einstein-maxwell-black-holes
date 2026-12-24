import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_ADM_METRIC_IS_THE_UNIT_DETERMINANT_SHEAR_OF_ITS_OWN_MEASURED_LAPSE_AND_SPATIAL_BLOCK_ON_EVERY_ROTATING_WINDOW_M40
import TOD2_FORWARD_KN_ACTUAL_ONE_ORIGINAL_GAUSS_FRAME_ON_THE_ROTATING_BRANCH_ERASES_THE_ENTIRE_FIRST_COMPLEX_FIELD_AND_GIVES_THE_SINGLE_SECOND_FIELD_EINSTEIN_MAXWELL_SYSTEM_BEFORE_ANY_POLAR_PARAMETERS_M44
import TOD2_NORM_ACTUAL_EINSTEINMAXWELL_OPEN_GERM_R3
import TOD2_FORWARD_KN_ACTUAL_THE_ORIGINAL_PRESCRIBED_PRIMITIVE_IS_MINUS_D_TIMES_THE_COVARIANT_SHIFT_ON_THE_TRUE_ROTATING_SECTION_WITH_NO_METRIC_CONNECTION_OR_FORM_INPUT_M39

/-! The C₀=0 branch of the painted Gauss window is static in an open
four-dimensional room. A metric match confined to the three-dimensional
section cannot substitute for a Ricci equality. Here both the section
and its Killing translates use the same original Ernst metric and field. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive SwitchedFlux KNConverse EMClassification.PairedFlux
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
local notation "E" => SpaceTimeModel

theorem kn_actual_every_spacetime_point_is_a_true_time_translate_of_its_projected_original_section
    (t:ℝ) (y:E):
    restTimeWrittenSlice t (actualRecoveryProductSpace y)+(y 0-t) • eAxis 0=y:=by
  apply PiLp.ext
  intro j
  refine Fin.cases ?_ (fun i=>?_) j
  · change restTimeWrittenSlice t (actualRecoveryProductSpace y) 0+(y 0-t)*1=y 0
    rw [(rest_time_written_slice_reads t (actualRecoveryProductSpace y) 0).1]
    ring
  · change restTimeWrittenSlice t (actualRecoveryProductSpace y) i.succ+(y 0-t)*(if i.succ=0 then 1 else 0)=y i.succ
    rw [(rest_time_written_slice_reads t (actualRecoveryProductSpace y) i).2]
    simp only [Fin.succ_ne_zero,ite_false,mul_zero,add_zero]
    rfl

theorem kn_actual_the_registered_genuine_native_metric_itself_is_stationary_through_whole_original_Killing_translates
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let G:=registeredAngleMetric g U (fun _:ℝ=>w) (Real.pi/2)
    ∀t:ℝ,∀x∈Ω,x+t • eAxis 0∈Ω→G (x+t • eAxis 0)=G x:=by
  intro U D w G t x hx ht
  let y:=x+t • eAxis 0
  have gg:g y=g x:=by ext i j;exact P.gStationary i j t x hx ht
  have ee:Er y=Er x:=P.ernst.ernstStationary t x hx ht
  have dd:D y=D x:=by change Complex.normSq (chiAngle ((1-Er y)/2) _) = Complex.normSq (chiAngle ((1-Er x)/2) _);rw [ee]
  have ww:w y=w x:=by unfold w actualRecoveryNativeGaugeFromOldMetric;rw [dd,gg]
  change actualRankMetric (g y) stationTime (w y) (D y)=actualRankMetric (g x) stationTime (w x) (D x)
  rw [gg,ww,dd]

theorem kn_actual_the_zero_true_shift_price_from_one_original_physical_section_gives_the_full_four_dimensional_static_metric_germ_and_its_true_electrovac_system
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (b:E→ℝ) (safe:∀z∈Ω,0<1+g z 0 0) (s:ℝ) (sgn:s=1∨s= -1) (t:ℝ):
    let U:=originalU Er
    let D:=registeredAngleD U (Real.pi/2)
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F H W (Real.pi/2)
    let B:=registeredAngleSecond U H W (Real.pi/2)
    let Ω₀:=actualRecoveryPrescribedNativeSpatialCurvature w U H
    let σ:=restTimeWrittenSlice t
    let h:=fun q=>restMassPhysicalSpatialBlock G (σ q)
    let N:=fun q=>restMassTrueGraphLapse G (σ q)
    let X:=fun q=>actualRecoveryTrueProductShift G (σ q)
    let O:=Ω∩(σ∘actualRecoveryProductSpace)⁻¹' Ω
    (∀z∈Ω,knActualCanonicalRoundMeasuredGaussAt G (readRealTwo A) (readRealTwo B) Ω₀ s (b z) z) →
    (∀q,σ q∈Ω→(∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h q) v) ∧ endMatrixPair (h q) (X q) (X q)=0) →
    IsOpen O ∧ EqOn G (actualRecoveryStaticWritten (fun q=>N q^2) h) O ∧
       ∀y∈O,EinsteinMaxwellAt (actualRecoveryStaticWritten (fun q=>N q^2) h) (readRealTwo B) y:=by
  intro U D w W G A B Ω₀ σ h N X O measured price
  have sc:Continuous σ:=continuous_iff_continuousAt.mpr (fun q=>(rest_time_written_slice_hasFDerivAt t q).continuousAt)
  have op:IsOpen O:=P.ernst.isOpen.inter (P.ernst.isOpen.preimage (sc.comp actualRecoveryProductSpace.continuous))
  have stem (q:SpaceModel) (hq:σ q∈Ω):G (σ q)=actualRecoveryStaticBlock (N q^2) (h q):=by
    obtain ⟨pos,zp⟩:=price q hq
    have zero:(X q).ofLp=0:=by
      by_contra ne
      exact (ne_of_gt (pos _ ne)) zp
    obtain ⟨conn,lor,sy,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart Ω g Er Φ F H P safe (σ q) hq pos
    have sh:=kn_actual_the_entire_genuine_original_ADM_metric_is_the_unit_determinant_shear_of_its_actual_normal_lapse_and_spatial_metric G (σ q) conn lor sy pos
    have one:knActualUnitDetADMShear (X q).ofLp=1:=by
      rw [zero]
      ext i j
      refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun c=>?_) j <;>
        simp [knActualUnitDetADMShear,Matrix.one_apply,Ne.symm (Fin.succ_ne_zero _)]
    change G (σ q)=(knActualUnitDetADMShear (X q).ofLp).transpose*actualRecoveryStaticBlock (N q^2) (h q)*(knActualUnitDetADMShear (X q).ofLp) at sh
    simpa only [one,Matrix.transpose_one,one_mul,mul_one] using sh
  have germ:EqOn G (actualRecoveryStaticWritten (fun q=>N q^2) h) O:=by
    intro y hy
    let q:=actualRecoveryProductSpace y
    have f:σ q+(y 0-t) • eAxis 0=y:=kn_actual_every_spacetime_point_is_a_true_time_translate_of_its_projected_original_section t y
    have ht:σ q+(y 0-t) • eAxis 0∈Ω:=by rw [f];exact hy.1
    have eq:=kn_actual_the_registered_genuine_native_metric_itself_is_stationary_through_whole_original_Killing_translates Ω g Er Φ F H P (y 0-t) (σ q) hy.2 ht
    change G (σ q+(y 0-t) • eAxis 0)=G (σ q) at eq
    rw [f] at eq
    exact eq.trans (stem q hy.2)
  refine ⟨op,germ,?_⟩
  intro y hy
  have em:EinsteinMaxwellAt G (readRealTwo B) y:=
    (kn_actual_the_original_physical_Gauss_frame_gives_the_single_electrovac_tensor_system_and_the_entire_first_field_zero_without_any_radial_registration Ω g Er Φ F H P b safe s sgn measured y hy.1).2.2
  exact (norm_actual_EinsteinMaxwellAt_congr_same_open_tensor_germs O op G (readRealTwo B)
    _ (readRealTwo B) germ (fun _ _=>rfl) y hy).mp em

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_zero_true_shift_price_from_one_original_physical_section_gives_the_full_four_dimensional_static_metric_germ_and_its_true_electrovac_system
