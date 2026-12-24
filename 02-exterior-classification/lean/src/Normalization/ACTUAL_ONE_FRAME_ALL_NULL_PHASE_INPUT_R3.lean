import TOD2_NORM_ACTUAL_NULL_ONE_FIXED_FRAME_ALL_TRUE_PLANES_R3
import TOD2_NORM_TRUE_PHASE_REGULARITY_AND_RATES_ONE_CUTOFF
import TOD2_NORM_ACTUAL_NORMALIZED_MIXED_MAXWELL_GREEN_R4
import TOD2_NORM_TRUE_PLANE_MAXWELL_JOINT_CUTOFF_R6
import TOD2_NORM_TRUE_FAR_SPATIAL_GEOMETRY_INPUT_R5

/-! Gather the actual transverse initial data from the original H.
There is one normalized chart, one unscaled spin-0/frame choice,
and a uniform native cutoff. Each large height supplies a true
radial graph, true Maxwell primitive and true twist. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP Tod4
open scoped Manifold Topology ContDiff Matrix ComplexConjugate
noncomputable section
set_option maxRecDepth 4940
set_option maxHeartbeats 4650000
local notation "E" => SpaceModel
local notation "X" => NormPlane
local notation "V" => SpaceTimeModel
local notation "D" => normActualOrdinaryPartial
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace V M] [ChartedSpace E S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

structure NormActualPhaseNativeInput (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ)
    (R K δ:ℝ) : Prop where
  raw : ∀x:E,R<‖x‖→let W := fun n:ℝ=>K*‖x‖^(-n-δ:ℝ)
    0<f x ∧ NormWeightedCartesianJet f 0 x (W 0) (W 1) (W 2) ∧
    (∀i:Ix3,NormWeightedCartesianJet (fun y=>b y i) (if i=2 then 1 else 0) x (W 0) (W 1) (W 2)) ∧
    (∀i j:Ix3,NormWeightedCartesianJet (fun y=>h y i j) (if i=j then 1 else 0) x (W 0) (W 1) (W 2)) ∧
    1/2≤b x 2 ∧
    (∀i:Fin 2,NormWeightedCartesianJet (fun y=>normActualTransverseShiftRatio b y i) 0 x (W 0) (W 1) (W 2)) ∧
    (h x)ᵀ=h x
  native : ∀x:E,R<‖x‖→
    let r := ‖x‖
    let C := fun y=>normActualRawPhaseC (normActualStationaryRawPhaseField f b h y)
    let ell := normActualNativeEllOfRawWords f b h
    let twist := normActualNativeTwistCutWords f b h
    (∀i j:Fin 2,ContDiffAt ℝ 1 (fun y=>C y i j) x ∧
      |C x i j-normPhysicalPlanarQuarterTurn i j|≤K*r^(-δ:ℝ) ∧ |C x i j|≤K ∧
      ∀k:Ix3,|D (fun y=>C y i j) (endUnitAxis k) x|≤K*r^(-1-δ:ℝ)) ∧
    (∀i:Fin 2,ContDiffAt ℝ 1 (fun y=>ell y i) x ∧ |ell x i|≤K*r^(-1-δ:ℝ) ∧
      ∀k:Ix3,|D (fun y=>ell y i) (endUnitAxis k) x|≤K*r^(-2-δ:ℝ)) ∧
    (∀i:Ix4,ContDiffAt ℝ 1 (fun y=>twist y i) x ∧ |twist x i|≤K*r^(-1-δ:ℝ) ∧
      ∀k:Ix3,|D (fun y=>twist y i) (endUnitAxis k) x|≤K*r^(-2-δ:ℝ)) ∧
    (∀i:Ix3,|D f (endUnitAxis i) x|≤K*r^(-1-δ/2:ℝ)*Real.sqrt (f x))

structure NormActualSameGraphSource (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ)
    (F:Cov2) (Z δ K L:ℝ) (v:X→ℝ) (φ:X→ℂ) : Prop where
  v2 : ContDiff ℝ 2 v
  amp : ∀x,|v x|≤normTransverseRadius Z x/4
  radial : ∀x,normDot x (normActualPhysicalTiltOnPlane (normActualTransverseShiftRatio b) Z v x)=0
  slope : ∀x i,|fderiv ℝ v x (normTruePlanarEndpointAxis i)|≤L*(normTransverseRadius Z x)^(-δ:ℝ)
  phi2 : ContDiff ℝ 2 φ
  Wreg : let P := fun x=>normOriginalNullCollarChartC2 (ContinuousLinearMap.id ℝ E) Z v (0,x)
    let g : Cov2 := fun z=>let y := normNativeOriginalSpatialProjection z
      normOriginalStationaryMetricBlock (f y) (b y) (h y)
    Differentiable ℝ (sectionPullOne P (normNativeSourceTwist g 1))
  potential : let P := fun x=>normOriginalNullCollarChartC2 (ContinuousLinearMap.id ℝ E) Z v (0,x)
    let g : Cov2 := fun z=>let y := normNativeOriginalSpatialProjection z
      normOriginalStationaryMetricBlock (f y) (b y) (h y)
    let A := sectionPullOne P (fun y=>chartB F y (eAxis 0))
    let B := sectionPullOne P (fun y=>chartB (writtenFixedHodge g F 1) y (eAxis 0))
    ∀x u,fderiv ℝ φ x u=(A x u:ℂ)+Complex.I*(B x u:ℂ)
  green : let P := fun x=>normOriginalNullCollarChartC2 (ContinuousLinearMap.id ℝ E) Z v (0,x)
    let g : Cov2 := fun z=>let y := normNativeOriginalSpatialProjection z
      normOriginalStationaryMetricBlock (f y) (b y) (h y)
    let W := sectionPullOne P (normNativeSourceTwist g 1)
    ∀x u v,sectionExteriorAt W x u v=4*(star (fderiv ℝ φ x u)*fderiv ℝ φ x v).im
  spacetime : ∀x:X,
    let z := normActualNormalizedCollarNativeMark Z v (0,x)
    let g : Cov2 := fun z=>let y := normNativeOriginalSpatialProjection z
      normOriginalStationaryMetricBlock (f y) (b y) (h y)
    let B := writtenFixedHodge g F 1
    let W := normNativeSourceTwist g 1
    let A := chartB F z (eAxis 0)
    let E₁ := chartB B z (eAxis 0)
    DifferentiableAt ℝ W z ∧ (∀u v,sectionExteriorAt W z u v=4*(A u*E₁ v-A v*E₁ u)) ∧
    (∀i j:Ix4,F z i j= -F z j i ∧ |F z i j|≤K*(normTransverseRadius Z x)^(-1-δ/2:ℝ) ∧
      |B z i j|≤K*(normTransverseRadius Z x)^(-1-δ/2:ℝ)) ∧
    ∀i:Fin 2,‖fderiv ℝ φ x (normTruePlanarEndpointAxis i)‖≤(2*(1+L)*K)*(normTransverseRadius Z x)^(-1-δ/2:ℝ)

theorem ClassificationInput.norm_actual_one_fixed_null_input_for_entire_plane_conversion
    (H:ClassificationInput (M:=M) (S:=S)) (null:H.normActualContinuousNullFarPhase) :
    ∃(a δ:ℝ) (Q:E→L[ℝ]E),0<a ∧ 0<δ ∧ δ<1 ∧
      let f := H.normActualNormalizedNullLapse a Q
      let b := H.normActualNormalizedNullShift a Q
      let h := H.normActualNormalizedSpatialMetric Q
      let L := normNullPhaseNativeSpacetimeLinear a Q
      let J := fluxTransferMatrix L
      let F : Cov2 := fun z=>Jᵀ*(show FourMatrix from H.normRealTailWrittenTensor H.F (L z))*J
      ∃R K B L:ℝ,R≥1 ∧ K≥1 ∧ B≥1 ∧ 0≤L ∧
        NormActualPhaseNativeInput f b h R K δ ∧
        ∀Z≥B,∃v:X→ℝ,∃φ:X→ℂ,NormActualSameGraphSource f b h F Z δ K L v φ := by
  obtain ⟨a,δ,Q,a0,d0,d1,dα,qi,qn,R₀,B₀,K₀,r₀,b₀,k₀,raw,graph⟩ :=
    H.norm_actual_null_one_fixed_frame_all_true_planes null
  refine ⟨a,δ,Q,a0,d0,d1,?_⟩
  intro f b h L₀ J F
  obtain ⟨R₁,r₁,K₁,k₁,k₁',native⟩ := norm_actual_same_true_phase_all_native_prices f b h R₀ K₀ δ k₀ d0
    (fun x hx=>⟨(raw x hx).1,(raw x hx).2.1,(raw x hx).2.2.1,(raw x hx).2.2.2.1⟩)
  obtain ⟨R₂,_r₂,gauge⟩ := H.norm_actual_normalized_twist_Maxwell_all_slots a a0 Q qi qn
  obtain ⟨R₃,_r₃,K₃,k₃,Maxwell⟩ := H.norm_actual_Maxwell_all_same_graph_decay a δ a0 d0 dα Q qi qn
  let R := max R₀ (max R₁ (max R₂ R₃))
  let K := K₁+K₃+1
  let B := max B₀ (max 1 (2*R+1))
  let L := 2*(K₀*((2:ℝ)^δ+2*2^(1+δ:ℝ)))/(1-δ)
  have c₀ : R₀≤R := le_max_left _ _
  have c₁ : R₁≤R := (le_max_left _ _).trans (le_max_right _ _)
  have c₂ : R₂≤R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have c₃ : R₃≤R := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have R1 : 1≤R := (le_max_right H.R 1).trans (r₀.trans c₀)
  have B1 : 1≤B := (le_max_left (1:ℝ) _).trans (le_max_right _ _)
  have K1 : 1≤K := by unfold K;linarith only [k₁',k₃]
  have g₀ : K₀≤K := by unfold K;linarith only [k₁,k₃]
  have g₁ : K₁≤K := by unfold K;linarith only [k₃]
  have g₃ : K₃≤K := by unfold K;linarith only [k₁']
  have L0 : 0≤L := by
    unfold L
    exact div_nonneg (by positivity) (sub_pos.mpr d1).le
  refine ⟨R,K,B,L,R1,K1,B1,L0,⟨?_,?_⟩,?_⟩
  · intro x hx W
    obtain ⟨a,b,c,d,e,ff⟩ := raw x (c₀.trans_lt hx)
    have ex (n:ℝ) : K₀*‖x‖^(-n-δ:ℝ)≤W n := mul_le_mul_of_nonneg_right g₀ (Real.rpow_nonneg (norm_nonneg _) _)
    have sz : H.R<‖Q x‖ := by rw [qn];exact ((le_max_left H.R 1).trans r₀).trans_lt (c₀.trans_lt hx)
    exact ⟨a,⟨b.reg,b.value.trans (ex 0),fun i=>(b.first i).trans (ex 1),fun i j=>(b.second i j).trans (ex 2)⟩,
      fun i=>⟨(c i).reg,(c i).value.trans (ex 0),fun j=>((c i).first j).trans (ex 1),fun j l=>((c i).second j l).trans (ex 2)⟩,
      fun i j=>⟨(d i j).reg,(d i j).value.trans (ex 0),fun t=>((d i j).first t).trans (ex 1),fun t s=>((d i j).second t s).trans (ex 2)⟩,
      e,fun i=>⟨(ff i).reg,(ff i).value.trans (ex 0),fun j=>((ff i).first j).trans (ex 1),fun j l=>((ff i).second j l).trans (ex 2)⟩,
      H.norm_actual_normalized_spatial_is_true_symmetric Q x sz⟩
  · intro x hx r C ell twist
    obtain ⟨a,b,c,d⟩ := native x (c₁.trans_lt hx)
    have ex (n:ℝ) : K₁*r^n≤K*r^n := mul_le_mul_of_nonneg_right g₁ (Real.rpow_nonneg (norm_nonneg _) _)
    exact ⟨fun i j=>⟨(a i j).1,(a i j).2.1.trans (ex _),(a i j).2.2.1.trans g₁,fun k=>((a i j).2.2.2 k).trans (ex _)⟩,
      fun i=>⟨(b i).1,(b i).2.1.trans (ex _),fun k=>((b i).2.2 k).trans (ex _)⟩,
      fun i=>⟨(c i).1,(c i).2.1.trans (ex _),fun k=>((c i).2.2 k).trans (ex _)⟩,
      fun i=>(d i).trans (mul_le_mul_of_nonneg_right (ex _) (Real.sqrt_nonneg _))⟩
  · intro Z hz
    have z1 : 1≤Z := B1.trans hz
    have z0 : 0<Z := zero_lt_one.trans_le z1
    have hR : R<Z/2 := by have q := (le_max_right (1:ℝ) (2*R+1)).trans ((le_max_right _ _).trans hz);linarith only [q]
    obtain ⟨v,φ,v2,amp,rad,sl,φ2,W,P,G⟩ := graph Z ((le_max_left _ _).trans hz)
    have slope (x:X) (i:Fin 2) : |fderiv ℝ v x (normTruePlanarEndpointAxis i)|≤L :=
      (sl x i).trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos
        (z1.trans ((le_abs_self Z).trans (norm_original_transverse_radius_covers_both_coordinates Z x).1))
        (neg_nonpos.mpr d0.le)) L0).trans_eq (mul_one _))
    refine ⟨v,φ,⟨v2,amp,rad,sl,φ2,W,P,G,fun x=>?_⟩⟩
    let z := normActualNormalizedCollarNativeMark Z v (0,x)
    have point : normNativeOriginalSpatialProjection z=normPhysicalUnscaledTransverseCollar Z v (0,x) := by
      change (normOriginalTailFrame.symm (normOriginalTailFrame
        (0,normPhysicalUnscaledTransverseCollar Z v (0,x)))).2=_
      rw [normOriginalTailFrame.symm_apply_apply]
    have hZ : R<‖normNativeOriginalSpatialProjection z‖ := by
      rw [point]
      obtain ⟨_,h₁,h₂,_,_⟩ := norm_actual_true_plane_native_radius_weights Z δ z0 d0 v amp x
      exact hR.trans_le ((div_le_div_of_nonneg_right h₁ (by norm_num : (0:ℝ)≤2)).trans h₂)
    obtain ⟨diff,green⟩ := gauge z (c₂.trans_lt hZ)
    obtain ⟨bound,φB,_,_⟩ := Maxwell Z L (c₃.trans_lt hR) L0 v φ amp v2 slope P x
    let w := (normTransverseRadius Z x)^(-1-δ/2:ℝ)
    have w0 : 0≤w := Real.rpow_nonneg (norm_transverse_physical_radius_pos Z z0 x).le _
    have e : K₃*w≤K*w := mul_le_mul_of_nonneg_right g₃ w0
    refine ⟨diff,green,fun i j=>⟨(bound i j).1,(bound i j).2.1.trans e,(bound i j).2.2.trans e⟩,fun i=>?_⟩
    calc
      _≤(2*(1+L)*K₃)*w := φB i
      _=2*(1+L)*(K₃*w) := by ring
      _≤2*(1+L)*(K*w) := mul_le_mul_of_nonneg_left e (by positivity)
      _=(2*(1+L)*K)*w := by ring

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_one_fixed_null_input_for_entire_plane_conversion
