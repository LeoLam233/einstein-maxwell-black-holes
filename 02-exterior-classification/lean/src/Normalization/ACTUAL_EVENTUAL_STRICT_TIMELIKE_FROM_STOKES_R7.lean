import TOD2_NORM_TRUE_PLANE_MEASURED_GEOMETRY_R5
import TOD2_NORM_TRUE_PLANE_MEASURED_MAXWELL_R3
import TOD2_NORM_TRUE_PLANE_INTEGRAL_RECEIPT_ASSEMBLY_R8
import TOD2_NORM_TRUE_FIXED_COMMON_HEIGHT_FOR_SMALLNESS

/-! Recheck after the disconnected machine run. C30R §2: use the original physical Maxwell field, original
stationary metric and their true end charts. Fix the constants
before the arbitrarily large height. The original D∞ does not
enter the null exclusion, so there is no circular use of the
eventual timelike conclusion, light-ray openness or global DOC
orientation. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP Tod4
open scoped Manifold Topology ContDiff Matrix ComplexConjugate
noncomputable section
set_option maxRecDepth 5050
set_option maxHeartbeats 5000000
local notation "E" => SpaceModel
local notation "X" => NormPlane
local notation "V" => SpaceTimeModel
local notation "w" => normTransverseVerticalDirection
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace V M] [ChartedSpace E S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_continuous_null_end_phase_is_impossible
    (H:ClassificationInput (M:=M) (S:=S)) (null:H.normActualContinuousNullFarPhase) : False := by
  obtain ⟨a,δ,Q,a0,d0,d1,R,K,B,L,R1,K1,B1,L0,input,planes⟩ :=
    H.norm_actual_one_fixed_null_input_for_entire_plane_conversion null
  let f := H.normActualNormalizedNullLapse a Q
  let b := H.normActualNormalizedNullShift a Q
  let h := H.normActualNormalizedSpatialMetric Q
  let L₀ := normNullPhaseNativeSpacetimeLinear a Q
  let J := fluxTransferMatrix L₀
  let F : Cov2 := fun z=>Jᵀ*(show FourMatrix from H.normRealTailWrittenTensor H.F (L₀ z))*J
  let K₁ := normTruePlaneGeometryRowConstant K L δ
  let K₂ := normTruePlanePhysicalMaxwellConstant K L δ
  let K₃ := normTruePlanePhysicalMixBase K L δ
  let Kall := 1+K₁+K₂+K₃
  have k0 : 0≤K := zero_le_one.trans K1
  have k₁ : 0≤K₁ := by unfold K₁ normTruePlaneGeometryRowConstant normTruePlaneBaseRowConstant;positivity
  have k₂ : 0≤K₂ := by
    unfold K₂ normTruePlanePhysicalMaxwellConstant normTruePlanePhysicalHelicityConstant normTruePlanePhysicalMixBase
    positivity
  have k₃ : 0≤K₃ := by unfold K₃ normTruePlanePhysicalMixBase;positivity
  have A1 : 1≤Kall := by unfold Kall;linarith only [k₁,k₂,k₃]
  have A0 : 0≤Kall := zero_le_one.trans A1
  have H₁ : K₁≤Kall := by unfold Kall;linarith only [k₂,k₃]
  have H₂ : K₂≤Kall := by unfold Kall;linarith only [k₁,k₃]
  have H₃ : K₃≤Kall := by unfold Kall;linarith only [k₁,k₂]
  obtain ⟨B₁,_B₁,pad⟩ := norm_actual_true_buffer_for_the_same_open_phase R K δ (1/720) k0 d0 (by norm_num)
  obtain ⟨B₂,_B₂,small⟩ := norm_actual_uniform_height_pays_same_all_smallness R Kall δ A1 d0
  obtain ⟨C,c,stokes⟩ := norm_true_plane_measured_rows_produce_Stokes_receipt Kall A1
  apply norm_true_null_phase_excluded_by_actual_height_receipts (max B (max B₁ B₂)) δ (40*Kall) C d0 c
  intro Z hZ z0
  have large : B≤Z := (le_max_left _ _).trans hZ
  have h₁ : B₁≤Z := (le_max_left _ _).trans ((le_max_right _ _).trans hZ)
  have h₂ : B₂≤Z := (le_max_right _ _).trans ((le_max_right _ _).trans hZ)
  obtain ⟨z1,_cut,hsmall,hA,hU⟩ := small Z h₂
  obtain ⟨v,φ,graph⟩ := planes Z large
  have msmall : K₃*Z^(-δ:ℝ)≤1/720 := (mul_le_mul_of_nonneg_right H₃ (Real.rpow_nonneg z0.le _)).trans hsmall
  let P := normPhysicalUnscaledTransverseCollar Z v
  let Jp := normActualNormalizedCollarNativeMark Z v
  let g : Cov2 := fun z=>let u := normNativeOriginalSpatialProjection z
    normOriginalStationaryMetricBlock (f u) (b u) (h u)
  let twist := normNativeSourceTwist g 1
  let form := sectionPullOne (fun x=>normOriginalNullCollarChartC2 (ContinuousLinearMap.id ℝ E) Z v (0,x)) twist
  let f₀ := fun x:X=>f (P (0,x))
  let D := fun x:X=>sectionPullOne Jp twist (0,x) w
  let G := fun x:X=>fderiv ℝ (f∘P) (0,x) w
  let A := normActualPhysicalTiltOnPlane (normActualTransverseShiftRatio b) Z v
  let C₀ := fun x=>normActualRawPhaseC (normActualStationaryRawPhaseField f b h (P (0,x)))
  let ell := fun x=>let L := normActualNativeEllOfRawWords f b h (P (0,x));(L 0,L 1)
  obtain ⟨freg,Dreg,Greg,Areg,Creg,lreg,_k,Grow⟩ :=
    norm_actual_true_plane_measured_geometry f b h R K δ L Z K1 L0 d0 z1 input (pad Z h₁)
      v graph.v2 graph.amp graph.slope
  have Mrow :=
    norm_actual_true_normalized_plane_Maxwell_receipts_for_Stokes f b h F R K δ L Z K1 L0 d0 z1 input
      (pad Z h₁) msmall v φ graph
  apply stokes Z δ z1 d0 (by linarith only [d1]) hA hU f₀ D G A ell C₀ form φ
    freg Dreg Greg Areg lreg Creg graph.Wreg graph.phi2 graph.radial
    (fun x=>by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,q,_⟩ := Grow x; exact q)
    (fun x=>by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,q⟩ := Grow x; exact q) graph.green
  intro x r p U₀ rem W
  obtain ⟨f0,fV,gP,grP,fP,dV,gV,aV,ellV,wV,cV,curl,_sq,_tw⟩ := Grow x
  obtain ⟨phi,hel,m₁,m₂⟩ := Mrow x
  have r0 : 0<r := norm_transverse_physical_radius_pos Z z0 x
  have pw₁ (n:ℝ) : K₁*r^n≤Kall*r^n := mul_le_mul_of_nonneg_right H₁ (Real.rpow_nonneg r0.le _)
  have pw₂ (n:ℝ) : K₂*r^n≤Kall*r^n := mul_le_mul_of_nonneg_right H₂ (Real.rpow_nonneg r0.le _)
  have pp : 0≤p := mul_nonneg (Real.rpow_nonneg r0.le _) (Real.sqrt_nonneg _)
  have Pprice : K₁*p≤Kall*p := mul_le_mul_of_nonneg_right H₁ pp
  have Bprice : K₂*K₂≤Kall*Kall := mul_le_mul H₂ H₂ k₂ A0
  have e₁ : 12*(K₂*K₂*r^(-δ:ℝ))*W≤12*(Kall*Kall*r^(-δ:ℝ))*W :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Bprice (Real.rpow_nonneg r0.le _)) (by norm_num))
      (by unfold W;positivity)
  have e₂ : K₂*r^(-δ/2:ℝ)*|U₀|≤Kall*r^(-δ/2:ℝ)*|U₀| := mul_le_mul_of_nonneg_right (pw₂ _) (abs_nonneg _)
  refine ⟨f0,fV.trans (pw₁ _),gP.trans Pprice,grP.trans Pprice,fP.trans Pprice,dV.trans (pw₁ _),
    gV.trans (pw₁ _),aV.trans (pw₁ _),ellV.trans (pw₁ _),wV.trans (pw₁ _),
    fun i j=>⟨(cV i j).1.trans H₁,(cV i j).2.1.trans (pw₁ _),fun k=>((cV i j).2.2 k).trans (pw₁ _)⟩,
    fun u hu=>(phi u hu).trans (pw₂ _),?_,?_,m₁.trans (add_le_add e₁ e₂),m₂.trans (add_le_add e₁ e₂)⟩
  · exact curl.trans (add_le_add (mul_le_mul_of_nonneg_right H₁ (by positivity))
      (mul_le_mul_of_nonneg_right (pw₁ _) (by positivity)))
  · exact hel.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right H₂ (Real.rpow_nonneg z0.le _)) (by positivity))

theorem ClassificationInput.norm_original_stationary_field_uniformly_timelike_near_actual_end
    (H:ClassificationInput (M:=M) (S:=S)) : H.normActualUniformStationaryMargin :=
  H.norm_original_timelike_or_exact_same_null_phase.resolve_right
    H.norm_actual_continuous_null_end_phase_is_impossible

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_continuous_null_end_phase_is_impossible
#print axioms EMClassification.ClassificationInput.norm_original_stationary_field_uniformly_timelike_near_actual_end
