import TOD2_NORM_ACTUAL_ONE_FRAME_ALL_NULL_PHASE_INPUT_R3
import TOD2_NORM_TRUE_PLANE_NATIVE_REG_ASSEMBLY_R2
import TOD2_NORM_TRUE_PLANE_CIRCULATION_SCALE_R3
import TOD2_NORM_TRUE_PLANE_TWIST_WEIGHT_FROM_NATIVE
import TOD2_NORM_TRUE_DB_CURL_PRICE_RECEIVING_L2_R4
import TOD2_NORM_ACTUAL_PHASE_COLLAR_POINTWISE_CURL_R5
import TOD2_NORM_ACTUAL_PLANAR_C_MULTIPLIER_COEFFICIENTS_R3

/-! All measured geometric rows of the same physical null plane.
A single height threshold gives the open collar and the
correct orders for positive lapse, twist, and the radial gauge.
No Maxwell estimate or other solution is used here. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP Tod4
open scoped Topology ContDiff Matrix
noncomputable section
set_option maxRecDepth 4960
set_option maxHeartbeats 4800000
local notation "E" => SpaceModel
local notation "X" => NormPlane
local notation "U" => NormTransverseCylinder
local notation "w" => normTransverseVerticalDirection
local notation "d" => normActualOrdinaryPartial

def normTruePlaneBaseRowConstant (K L δ:ℝ) : ℝ :=
  (1+L)*(K*(1+2^δ+2^(1+δ:ℝ)+2^(2+δ:ℝ)+2^(1+δ/2:ℝ)))+1

def normTruePlaneGeometryRowConstant (K L δ:ℝ) : ℝ :=
  let C := normTruePlaneBaseRowConstant K L δ
  C+(1+L)*C+2*C+96+64*C^2*(3+2*C)+2*C+1

theorem norm_actual_true_plane_measured_geometry
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ)
    (R K δ L Z:ℝ) (k:1≤K) (l0:0≤L) (d0:0<δ) (z1:1≤Z)
    (native:NormActualPhaseNativeInput f b h R K δ)
    (buffer:∃ρ:ℝ,R<ρ ∧ 0<ρ ∧ ρ<Z/2 ∧ K*ρ^(-δ:ℝ)≤1/720)
    (v:X→ℝ) (vr:ContDiff ℝ 2 v) (amp:∀x,|v x|≤normTransverseRadius Z x/4)
    (slope:∀x i,|fderiv ℝ v x (normTruePlanarEndpointAxis i)|≤L*(normTransverseRadius Z x)^(-δ:ℝ)) :
    let P := normPhysicalUnscaledTransverseCollar Z v
    let J := normActualNormalizedCollarNativeMark Z v
    let p := fun x=>P (0,x)
    let g : Cov2 := fun z=>let y := normNativeOriginalSpatialProjection z
      normOriginalStationaryMetricBlock (f y) (b y) (h y)
    let W := normNativeSourceTwist g 1
    let Wp := sectionPullOne (fun x=>normOriginalNullCollarChartC2 (ContinuousLinearMap.id ℝ E) Z v (0,x)) W
    let L₀ := f∘p
    let D := fun x:X=>sectionPullOne J W (0,x) w
    let G := fun x:X=>fderiv ℝ (f∘P) (0,x) w
    let A := normActualPhysicalTiltOnPlane (normActualTransverseShiftRatio b) Z v
    let C := fun x=>normActualRawPhaseC (normActualStationaryRawPhaseField f b h (p x))
    let ell := fun x=>let L := normActualNativeEllOfRawWords f b h (p x);(L 0,L 1)
    let B := normTruePlaneGeometryRowConstant K L δ
    ContDiff ℝ 2 L₀ ∧ ContDiff ℝ 1 D ∧ ContDiff ℝ 1 G ∧ ContDiff ℝ 1 A ∧
      (∀i j,ContDiff ℝ 1 (fun x=>C x i j)) ∧ Continuous ell ∧ 1≤B ∧
    ∀x:X,
      let r := normTransverseRadius Z x
      let P₀ := r^(-1-δ/2:ℝ)*Real.sqrt (L₀ x)
      0<L₀ x ∧ L₀ x≤B*r^(-δ:ℝ) ∧ |G x|≤B*P₀ ∧ ‖normGrad L₀ x‖≤B*P₀ ∧ L₀ x/r≤B*P₀ ∧
      |D x|≤B*r^(-1-δ:ℝ) ∧ |G x|≤B*r^(-1-δ:ℝ) ∧ ‖A x‖≤B*r^(-δ:ℝ) ∧
      ‖ell x‖≤B*r^(-1-δ:ℝ) ∧ ‖normSameSectionTwist Wp x‖≤B*r^(-1-δ:ℝ) ∧
      (∀i j:Fin 2,|C x i j|≤B ∧ |C x i j-normTransverseJ i j|≤B*r^(-δ:ℝ) ∧
        ∀s:Fin 2,|fderiv ℝ (fun y=>C y i j) x (normPlanarBasis s)|≤B*r^(-1-δ:ℝ)) ∧
      |killingTailPlanarCurl A x|≤B*(|D x|+|P₀|)+B*r^(-δ:ℝ)*(‖A x‖/r) ∧
      C x*C x=-(normActualPlanarSquareFactor C x) • (1:TransverseMatrix) ∧
      normSameSectionTwist Wp x=D x • A x+normTransverseAct (C x) (normGrad L₀ x-G x • A x)+L₀ x • ell x := by
  intro P J p g W Wp L₀ D G A C ell B
  obtain ⟨ρ,Rρ,ρ0,ρZ,pρ⟩ := buffer
  have z0 : 0<Z := zero_lt_one.trans_le z1
  have half : R<Z/2 := Rρ.trans ρZ
  have k0 : 0≤K := zero_le_one.trans k
  have nativeNear (x:X) := norm_actual_far_graph_point_and_nearby_are_in_original_open_tail R Z δ z0 d0 half v vr amp x
  have slopes (x:X) (i:Fin 2) : |fderiv ℝ v x (normTruePlanarEndpointAxis i)|≤L := by
    have r1 : 1≤normTransverseRadius Z x := z1.trans ((le_abs_self Z).trans (norm_original_transverse_radius_covers_both_coordinates Z x).1)
    exact (slope x i).trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos r1
      (neg_nonpos.mpr d0.le)) l0).trans_eq (mul_one _))
  have jr := norm_true_plane_native_Stokes_scalar_fields_are_regular f b h Z v vr (fun x=>by
    obtain ⟨a,b,c,hq₀,e,q,hs⟩ := native.raw (p x) (nativeNear x).1
    obtain ⟨C,l,W,_⟩ := native.native (p x) (nativeNear x).1
    exact ⟨b.reg,fun i=>(q i).reg.of_le (by decide),fun i j=>(C i j).1,
      fun i=>(l i).1,(W (2:Ix3).succ).1,fun i=>(c i).reg.differentiableAt (by decide)⟩)
  obtain ⟨Lj,Dj,Gj,Aj,Cj,ellj,read⟩ := jr
  let C₀ := normTruePlaneBaseRowConstant K L δ
  have C1 : 1≤C₀ := by
    unfold C₀ normTruePlaneBaseRowConstant
    have H : 0≤(1+L)*(K*(1+2^δ+2^(1+δ:ℝ)+2^(2+δ:ℝ)+2^(1+δ/2:ℝ))) := by positivity
    linarith only [H]
  have C0 : 0≤C₀ := zero_le_one.trans C1
  let Pl := 96+64*C₀^2*(3+2*C₀)+2*C₀
  have P0 : 0≤Pl := by unfold Pl;positivity
  have CB : C₀≤B := by
    have h : 0≤(1+L)*C₀ := by positivity
    change C₀≤C₀+(1+L)*C₀+2*C₀+96+64*C₀^2*(3+2*C₀)+2*C₀+1
    unfold Pl at P0
    linarith only [h,C0,P0]
  have NB : (1+L)*C₀≤B := by
    change (1+L)*C₀≤C₀+(1+L)*C₀+2*C₀+96+64*C₀^2*(3+2*C₀)+2*C₀+1
    have h : 0≤(1+L)*C₀ := by positivity
    unfold Pl at P0
    linarith only [C0,h,P0]
  have PB : Pl≤B := by
    change Pl≤C₀+(1+L)*C₀+2*C₀+96+64*C₀^2*(3+2*C₀)+2*C₀+1
    have h : 0≤(1+L)*C₀ := by positivity
    unfold Pl
    linarith only [C0,h]
  refine ⟨Lj,Dj,Gj,Aj,Cj,ellj,C1.trans CB,?_⟩
  intro x r P₀
  let y := p x
  obtain ⟨far,near⟩ := nativeNear x
  obtain ⟨r0,Zr,_,wt,hwt⟩ := norm_actual_true_plane_native_radius_weights Z δ z0 d0 v amp x
  obtain ⟨_,KC,LC,Bzero,Bone,Pre₁,Pre₂,Wpre,Ppre,Spre,Apre⟩ :=
    norm_true_plane_calibrate_uniform_first_second_row_prices r ‖y‖ δ K L r0 (z1.trans Zr) d0 k l0 wt hwt
  have brn (n:ℝ) : C₀*r^n≤B*r^n := mul_le_mul_of_nonneg_right CB (Real.rpow_nonneg r0.le _)
  obtain ⟨fl,fr,bs,hh,bt,qr,hS⟩ := native.raw y far
  have fD := fr.reg.differentiableAt (by decide)
  have bD (i:Ix3) := (bs i).reg.differentiableAt (by decide)
  obtain ⟨cData,ellData,twistData,pL⟩ := native.native y far
  have fp : f y≤K*‖y‖^(-δ:ℝ) := by
    have s := fr.value
    simpa only [sub_zero,abs_of_pos fl,neg_zero,zero_sub] using s
  have f1 (i:Ix3) : |d f (endUnitAxis i) y|≤K*‖y‖^(-1-δ:ℝ) := fr.first i
  have f2 (i j:Ix3) : |d (d f (endUnitAxis i)) (endUnitAxis j) y|≤K*‖y‖^(-2-δ:ℝ) := fr.second i j
  have fNear : ∀ᶠ a in 𝓝 ((0,x):U),DifferentiableAt ℝ f (P a) := near.mono (fun a ha=>
    ((native.raw (P a) ha).2.1.reg.differentiableAt (by decide)))
  obtain ⟨fP,gP,grP,gW,_gWW⟩ := norm_actual_graph_positive_native_lapse_G_and_second f Z δ K L z0 d0 k0 l0
    v vr x amp (slopes x) fNear ⟨fr.reg,fl,fp,pL,f1 2,f2 2 2⟩
  have pp0 : 0≤P₀ := mul_nonneg (Real.rpow_nonneg r0.le _) (Real.sqrt_nonneg _)
  have GP0 : K*2^(1+δ/2:ℝ)≤C₀ := calc
    _=(1:ℝ)*(K*2^(1+δ/2:ℝ)) := (one_mul _).symm
    _≤(1+L)*(K*2^(1+δ/2:ℝ)) := mul_le_mul_of_nonneg_right (by linarith only [l0]) (by positivity)
    _≤_ := Ppre
  have Gp : |G x|≤C₀*P₀ := gP.trans (mul_le_mul_of_nonneg_right GP0 pp0)
  have Gr : ‖normGrad L₀ x‖≤C₀*P₀ := grP.trans (mul_le_mul_of_nonneg_right Ppre pp0)
  have Fp : L₀ x/r≤C₀*P₀ := fP.trans (mul_le_mul_of_nonneg_right Spre pp0)
  have readD : D x=normActualNativeTwistCutWords f b h y (2:Ix3).succ := (read x).1
  have readG : G x=d f (endUnitAxis 2) y := (read x).2
  have DW : |D x|≤C₀*r^(-1-δ:ℝ) := by rw [readD];exact (twistData (2:Ix3).succ).2.1.trans Bone
  have GW : |G x|≤C₀*r^(-1-δ:ℝ) := by rw [readG];exact (f1 2).trans Bone
  have cPrice := norm_actual_C_ell_D_prices_convert_same_unscaled_radius f b h Z δ K L z0 d0 k0 l0 v amp x
    vr.contDiffAt (slopes x) ⟨cData,ellData,twistData⟩
  have qNative (a:E) (ha:R<‖a‖) (i:Fin 2) :
      NormWeightedCartesianJet (fun z=>normActualTransverseShiftRatio b z i) 0 a
        (K*‖a‖^(-δ:ℝ)) (K*‖a‖^(-1-δ:ℝ)) (K*‖a‖^(-2-δ:ℝ)) := by
    simpa only [neg_zero,zero_sub] using (native.raw a ha).2.2.2.2.2.1 i
  have AQ := norm_actual_transverse_graph_shift_A_Aw_from_original_phase
    (normActualTransverseShiftRatio b) Z v x δ K L R z0 half d0 k0 l0 vr amp (slope x) qNative
  have AW : ‖A x‖≤C₀*r^(-δ:ℝ) := by
    unfold A normActualPhysicalTiltOnPlane
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le ((AQ 0).1.trans Apre) ((AQ 1).1.trans Apre)
  have ellW : ‖ell x‖≤C₀*r^(-1-δ:ℝ) := by
    unfold ell
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le ((ellData 0).2.1.trans Bone) ((ellData 1).2.1.trans Bone)
  have WW := norm_actual_native_twist_same_planar_form_restriction_decay f b h Z z0 v x vr.contDiffAt
    (r^(-1-δ:ℝ)) C₀ L l0 (slopes x) ⟨fD,bD,fun i=>(twistData i.succ).2.1.trans Bone⟩
  have raw := norm_actual_far_graph_raw_phase_at_each_nearby_point f b h Z δ K (1/720) R z0 d0 k0 v vr amp x native.raw
    ⟨ρ,Rρ,ρ0,ρZ,pρ⟩
  have pt := raw.self_of_nhds
  have point₀ := pt
  obtain ⟨_,_,_,_,_,hτ,qτ⟩ := point₀
  have square := (norm_actual_stationary_C_same_scalar_square (f y) (1/720) (b y) (h y)
    fl (by norm_num) (by norm_num) hS bt hτ qτ).2
  have twist := norm_actual_Stokes_twist_row_is_same_native_physical_plane f b h Z z0 v x vr.contDiffAt
    (1/720) (by norm_num) (by norm_num) pt
  have r1 : 1≤r := z1.trans Zr
  have rr : r^(-δ:ℝ)≤1 := Real.rpow_le_one_of_one_le_of_nonpos r1 (neg_nonpos.mpr d0.le)
  have tiltBound (i:Fin 2) : |normActualTransverseShiftOffPlane (normActualTransverseShiftRatio b) Z v (0,x) i|≤C₀ :=
    ((AQ i).1.trans Apre).trans ((mul_le_mul_of_nonneg_left rr C0).trans_eq (mul_one _))
  have ellDiv (i:Fin 2) : |normActualNativeEllOfRawWords f b h y i|≤C₀/r := calc
    _≤C₀*r^(-1-δ:ℝ) := (ellData i).2.1.trans Bone
    _≤C₀*r^(-1:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le r1 (show (-1-δ:ℝ)≤ -1 by linarith only [d0])) C0
    _=_ := by rw [Real.rpow_neg_one,div_eq_mul_inv]
  have qW (i:Fin 2) : |fderiv ℝ (fun a=>normActualTransverseShiftOffPlane (normActualTransverseShiftRatio b) Z v a i)
      (0,x) (1,0)|≤C₀*r^(-1-δ:ℝ) := by
    rw [(norm_actual_transverse_A_and_Aw_same_q_axis _ Z v (0,x) vr.contDiffAt
      (fun j=>(qr j).reg.differentiableAt (by decide)) i).2]
    exact ((qr i).first 2).trans Bone
  have rawCurl := norm_actual_phase_graph_curl_paid_by_true_D_lapse f b h Z v x (1/720) r C₀
    (C₀*r^(-1-δ:ℝ)) vr.contDiffAt (by norm_num) le_rfl r0 C1 (by positivity)
    ⟨fl,fD,bD,hS,bt,hτ,qτ⟩ tiltBound qW (fun i j=>(cData i j).2.2.1.trans KC) ellDiv
  have Curl := norm_true_planar_curl_price_after_same_lapse_rows (D x) (G x) (L₀ x) P₀
    (killingTailPlanarCurl A x) r C₀ δ (A x) (normGrad L₀ x) r0 C1 fl.le pp0
    Gp Gr Fp (by rw [readD,readG];exact rawCurl)
  have CW : |killingTailPlanarCurl A x|≤B*(|D x|+|P₀|)+B*r^(-δ:ℝ)*(‖A x‖/r) :=
    Curl.trans (add_le_add (mul_le_mul_of_nonneg_right PB (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right PB (Real.rpow_nonneg r0.le _)) (by positivity)))
  have Caux : K*2^(1+δ:ℝ)≤C₀ := by
    let s : ℝ := 1+2^δ+2^(1+δ:ℝ)+2^(2+δ:ℝ)+2^(1+δ/2:ℝ)
    have a₁ : 0≤(2:ℝ)^δ := by positivity
    have a₂ : 0≤(2:ℝ)^(2+δ:ℝ) := by positivity
    have a₃ : 0≤(2:ℝ)^(1+δ/2:ℝ) := by positivity
    have s₁ : 2^(1+δ:ℝ)≤s := by unfold s;linarith only [a₁,a₂,a₃]
    have s0 : 0≤s := by unfold s;positivity
    have q := mul_nonneg l0 (mul_nonneg k0 s0)
    exact (mul_le_mul_of_nonneg_left s₁ k0).trans (by
      change K*s≤(1+L)*(K*s)+1
      nlinarith only [q])
  have cN (i j t:Fin 2) : |fderiv ℝ (fun y=>C y i j) x (normPlanarBasis t)|≤(1+L)*C₀*r^(-1-δ:ℝ) := by
    have h : normPlanarBasis t=normTruePlanarEndpointAxis t := by fin_cases t <;> rfl
    rw [h]
    exact ((cPrice.1 i j).2.2.2.2 t).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left Caux (by positivity)) (Real.rpow_nonneg r0.le _))
  refine ⟨fl,(fp.trans Bzero).trans (brn _),Gp.trans (mul_le_mul_of_nonneg_right CB pp0),
    Gr.trans (mul_le_mul_of_nonneg_right CB pp0),
    Fp.trans (mul_le_mul_of_nonneg_right CB pp0),DW.trans (brn _),GW.trans (brn _),
    AW.trans (brn _),ellW.trans (brn _),WW.trans (mul_le_mul_of_nonneg_right NB (Real.rpow_nonneg r0.le _)),
    ?_,CW,square,twist⟩
  intro i j
  have c0 : normPhysicalPlanarQuarterTurn i j=normTransverseJ i j := rfl
  refine ⟨(cData i j).2.2.1.trans (KC.trans CB),?_,fun t=>(cN i j t).trans
    (mul_le_mul_of_nonneg_right NB (Real.rpow_nonneg r0.le _))⟩
  rw [←c0]
  exact ((cData i j).2.1.trans Bzero).trans (brn _)

end
end EMClassification
#print axioms EMClassification.norm_actual_true_plane_measured_geometry
