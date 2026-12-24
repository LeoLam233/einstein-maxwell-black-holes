import TOD2_NORM_ACTUAL_ONE_FRAME_ALL_NULL_PHASE_INPUT_R3
import TOD2_NORM_TRUE_PLANE_CIRCULATION_SCALE_R3
import TOD2_NORM_TRUE_PLANE_NATIVE_REG_ASSEMBLY_R2
import TOD2_NORM_TRUE_PLANE_TWIST_WEIGHT_FROM_NATIVE
import TOD2_NORM_TRUE_SINGLE_PLANE_HELICITY_RECEIVER_R3

/-! The originally stationary Maxwell field produces the same
plane's helicity and the mixed physical twist error. The latter
pays the true off-plane contraction by \(r^{-\delta/2}|U|\), not
an extra Maxwell component or an independent solution. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP Tod4
open scoped Topology ContDiff Matrix ComplexConjugate
noncomputable section
set_option maxRecDepth 4950
set_option maxHeartbeats 4850000
local notation "E" => SpaceModel
local notation "X" => NormPlane
local notation "U" => NormTransverseCylinder
local notation "w" => normTransverseVerticalDirection
local notation "d" => normActualOrdinaryPartial

def normTruePlanePhysicalMixBase (K L δ:ℝ) : ℝ :=
  (1+L)*(K*(1+2^δ+2^(1+δ:ℝ)+2^(2+δ:ℝ)+2^(1+δ/2:ℝ)))+1+8*K+2*(1+L)*K

def normTruePlanePhysicalHelicityConstant (B:ℝ) : ℝ :=
  let c := 32*(64:ℝ)^2*B
  let m := 180*B
  4*c*Real.sqrt B+2*m+(2+4*m)*c

def normTruePlanePhysicalMaxwellConstant (K L δ:ℝ) : ℝ :=
  let B := normTruePlanePhysicalMixBase K L δ
  B+normTruePlanePhysicalHelicityConstant B

theorem norm_actual_true_normalized_plane_Maxwell_receipts_for_Stokes
    (f:E→ℝ) (b:E→Ix3→ℝ) (h:E→Matrix Ix3 Ix3 ℝ) (F:Cov2)
    (S K δ L Z:ℝ) (k:1≤K) (l0:0≤L) (d0:0<δ) (z1:1≤Z)
    (native:NormActualPhaseNativeInput f b h S K δ)
    (buffer:∃ρ:ℝ,S<ρ ∧ 0<ρ ∧ ρ<Z/2 ∧ K*ρ^(-δ:ℝ)≤1/720)
    (small:normTruePlanePhysicalMixBase K L δ*Z^(-δ:ℝ)≤1/720)
    (v:X→ℝ) (φ:X→ℂ) (graph:NormActualSameGraphSource f b h F Z δ K L v φ) :
    let P := normPhysicalUnscaledTransverseCollar Z v
    let J := normActualNormalizedCollarNativeMark Z v
    let g : Cov2 := fun z=>let u := normNativeOriginalSpatialProjection z
      normOriginalStationaryMetricBlock (f u) (b u) (h u)
    let L₀ := fun x:X=>f (P (0,x))
    let D := fun x:X=>sectionPullOne J (normNativeSourceTwist g 1) (0,x) w
    let G := fun x:X=>fderiv ℝ (f∘P) (0,x) w
    let A := normActualPhysicalTiltOnPlane (normActualTransverseShiftRatio b) Z v
    let C := fun x=>normActualRawPhaseC (normActualStationaryRawPhaseField f b h (P (0,x)))
    let B := normTruePlanePhysicalMaxwellConstant K L δ
    ∀x:X,let R := normTransverseRadius Z x
      let p := R^(-1-δ/2:ℝ)*Real.sqrt (L₀ x)
      let U₀ := Real.sqrt (Complex.normSq (normTransversePhi₁ φ x)+Complex.normSq (normTransversePhi₂ φ x))
      let rem := normGrad D x-normTransverseAct (C x) (normGrad G x)
      let W := |D x|+(|(A x).1|/R+|(A x).2|/R)+
        (|(normGrad L₀ x).1|+|(normGrad L₀ x).2|)+|G x|+|L₀ x|/R
      (∀u∈({(1,0),(0,1)}:Set X),‖fderiv ℝ φ x u‖≤B*R^(-1-δ/2:ℝ)) ∧
      ‖normTransversePhi₁ φ x+Complex.I*normTransversePhi₂ φ x‖≤B*Z^(-δ/2:ℝ)*
        (p+‖A x‖/R+‖normTransversePhi₁ φ x‖+‖normTransversePhi₂ φ x‖) ∧
      R*|rem.1|≤12*(B*B*R^(-δ:ℝ))*W+B*R^(-δ/2:ℝ)*|U₀| ∧
      R*|rem.2|≤12*(B*B*R^(-δ:ℝ))*W+B*R^(-δ/2:ℝ)*|U₀| := by
  intro P J g L₀ D G A C B x R p U₀ rem W
  obtain ⟨ρ,sρ,ρ0,ρZ,pρ⟩ := buffer
  have z0 : 0<Z := zero_lt_one.trans_le z1
  have half : S<Z/2 := sρ.trans ρZ
  have k0 : 0≤K := zero_le_one.trans k
  let y := P (0,x)
  let z := J (0,x)
  let κ := R^(-δ:ℝ)
  let ε := R^(-δ/2:ℝ)
  let wave := R^(-1-δ/2:ℝ)
  let H := normTruePlanePhysicalMixBase K L δ
  let C₀ := (1+L)*(K*(1+2^δ+2^(1+δ:ℝ)+2^(2+δ:ℝ)+2^(1+δ/2:ℝ)))+1
  have c0 : 0≤C₀ := by unfold C₀;positivity
  have HC : C₀≤H := by
    unfold H normTruePlanePhysicalMixBase
    change C₀≤C₀+8*K+2*(1+L)*K
    have q : 0≤2*(1+L)*K := by positivity
    linarith only [k0,q]
  have K8 : 8*K≤H := by
    unfold H normTruePlanePhysicalMixBase
    change 8*K≤C₀+8*K+2*(1+L)*K
    have q : 0≤2*(1+L)*K := by positivity
    linarith only [c0,q]
  have Kphi : 2*(1+L)*K≤H := by
    unfold H normTruePlanePhysicalMixBase
    change 2*(1+L)*K≤C₀+8*K+2*(1+L)*K
    linarith only [k0,c0]
  have KH : K≤H := (by linarith only [k0] : K≤8*K).trans K8
  have H1 : 1≤H := k.trans KH
  have H0 : 0≤H := k0.trans KH
  have cH : 0≤normTruePlanePhysicalHelicityConstant H := by
    unfold normTruePlanePhysicalHelicityConstant
    positivity
  have HB : H≤B := by change H≤H+normTruePlanePhysicalHelicityConstant H;linarith only [cH]
  have hB : normTruePlanePhysicalHelicityConstant H≤B := by
    change normTruePlanePhysicalHelicityConstant H≤H+normTruePlanePhysicalHelicityConstant H
    linarith only [H0]
  have ⟨r0,Zr,_,wt,hwt⟩ := norm_actual_true_plane_native_radius_weights Z δ z0 d0 v graph.amp x
  have κ0 : 0≤κ := Real.rpow_nonneg r0.le _
  have ε0 : 0≤ε := Real.rpow_nonneg r0.le _
  have wave0 : 0≤wave := Real.rpow_nonneg r0.le _
  have Upos : 0≤U₀ := Real.sqrt_nonneg _
  have ⟨far,_⟩ := norm_actual_far_graph_point_and_nearby_are_in_original_open_tail S Z δ z0 d0 half v graph.v2 graph.amp x
  obtain ⟨_,KC,LC,Bzero,Bone,Pre₁,Pre₂,Wpre,Ppre,Spre,Apre⟩ :=
    norm_true_plane_calibrate_uniform_first_second_row_prices R ‖y‖ δ K L r0 (z1.trans Zr) d0 k l0 wt hwt
  obtain ⟨f0,fr,bs,hh,bt,qr,hS⟩ := native.raw y far
  obtain ⟨cData,lData,wData,_⟩ := native.native y far
  obtain ⟨dW,green,exactF,φRate⟩ := graph.spacetime x
  have μ₀ : C₀*κ≤H*κ := mul_le_mul_of_nonneg_right HC κ0
  have fval : f y≤H*κ := by
    have s : f y≤K*‖y‖^(-δ:ℝ) := by simpa only [sub_zero,abs_of_pos f0,neg_zero,zero_sub] using fr.value
    exact (s.trans Bzero).trans μ₀
  have hval (i j:Ix3) := ((show |h y i j-(if i=j then 1 else 0)|≤K*‖y‖^(-δ:ℝ) from
    by simpa only [neg_zero,zero_sub] using (hh i j).value).trans Bzero).trans μ₀
  have qval (i:Fin 2) := ((show |normActualTransverseShiftRatio b y i|≤K*‖y‖^(-δ:ℝ) from
    by simpa only [sub_zero,neg_zero,zero_sub] using (qr i).value).trans Bzero).trans μ₀
  have raw := norm_actual_far_graph_raw_phase_at_each_nearby_point f b h Z δ K (1/720) S z0 d0 k0
    v graph.v2 graph.amp x native.raw ⟨ρ,sρ,ρ0,ρZ,pρ⟩
  have qNative (a:E) (ha:S<‖a‖) (i:Fin 2) :
      NormWeightedCartesianJet (fun q=>normActualTransverseShiftRatio b q i) 0 a
        (K*‖a‖^(-δ:ℝ)) (K*‖a‖^(-1-δ:ℝ)) (K*‖a‖^(-2-δ:ℝ)) := by
    simpa only [neg_zero,zero_sub] using (native.raw a ha).2.2.2.2.2.1 i
  have AQ := norm_actual_transverse_graph_shift_A_Aw_from_original_phase
    (normActualTransverseShiftRatio b) Z v x δ K L S z0 half d0 k0 l0 graph.v2 graph.amp (graph.slope x) qNative
  have tilt (i:Fin 2) : |normActualTransverseShiftOffPlane (normActualTransverseShiftRatio b) Z v (0,x) i|≤H := by
    have r1 : 1≤R := z1.trans Zr
    have rr : κ≤1 := Real.rpow_le_one_of_one_le_of_nonpos r1 (neg_nonpos.mpr d0.le)
    exact (((AQ i).1.trans Apre).trans μ₀).trans ((mul_le_mul_of_nonneg_left rr H0).trans_eq (mul_one _))
  have phi (i:Fin 2) : ‖fderiv ℝ φ x (normTruePlanarEndpointAxis i)‖≤H*wave :=
    (φRate i).trans (mul_le_mul_of_nonneg_right Kphi wave0)
  have helicity := norm_actual_one_true_plane_Physical_helicity_receives_slots f b h F Z δ H z1 d0 H1 small v φ x
    graph.v2.contDiffAt ⟨f0,fval,hS,bt,hval,qval⟩
    ⟨fun i j=>⟨(exactF i j).1,((exactF i j).2.1).trans (mul_le_mul_of_nonneg_right KH wave0),
        ((exactF i j).2.2).trans (mul_le_mul_of_nonneg_right KH wave0)⟩,graph.potential x⟩
  have n1 (s:ℝ) (hs:|s|≤K*‖y‖^(-1-δ:ℝ)) : R*|s|≤H*κ :=
    ((mul_le_mul_of_nonneg_left hs r0.le).trans Pre₁).trans μ₀
  have n2 (s:ℝ) (hs:|s|≤K*‖y‖^(-2-δ:ℝ)) : R^2*|s|≤H*κ :=
    ((mul_le_mul_of_nonneg_left hs (sq_nonneg R)).trans Pre₂).trans μ₀
  let gB := writtenFixedHodge g F 1
  have Bvert : |chartB F z (eAxis 0) (eAxis 3)|≤K*wave ∧ |chartB gB z (eAxis 0) (eAxis 3)|≤K*wave := by
    rw [chartB_axes,chartB_axes]
    exact (exactF 0 3).2
  have Win (s:ℝ) (hs:0≤s) : R*(8*(K*wave)*s)≤H*ε*s :=
    norm_true_plane_Maxwell_mixed_vertical_price R δ H K s r0 H0 K8 hs
  have m := norm_actual_true_native_physical_mixed_price f b h F Z z0 v graph.v2 x (1/720)
    (by norm_num) (by norm_num) raw R H κ ε U₀ r0 H1 κ0 φ
    ⟨fr.reg,fun i=>⟨(qr i).reg.differentiableAt (by decide),tilt i,n1 _ ((qr i).first 2)⟩,
      fun i j=>⟨(cData i j).1.differentiableAt (by decide),(cData i j).2.2.1.trans KH,n1 _ ((cData i j).2.2.2 2)⟩,
      fun i=>⟨(lData i).1.differentiableAt (by decide),n1 _ (lData i).2.1,n2 _ ((lData i).2.2 2)⟩,
      (wData (2:Ix3).succ).1.differentiableAt (by decide),n2 _ ((wData (2:Ix3).succ).2.2 2),n2 _ (fr.second 2 2)⟩
    ⟨dW,green,graph.potential x,⟨K*wave,Win U₀ Upos,Bvert.1,Bvert.2⟩⟩
    (norm_true_plane_actual_Maxwell_row_norm_le_U φ x)
  have eq (i:Fin 2) :=
    (norm_true_plane_restricted_fderiv_is_actual_horizontal f Z v x graph.v2.contDiffAt
      (fr.reg.differentiableAt (by decide)) i).symm
  let Wraw := |D x|+(|(A x).1|/R+|(A x).2|/R)+
    (|fderiv ℝ (f∘P) (0,x) (normTransverseHorizDirection 0)|+|fderiv ℝ (f∘P) (0,x) (normTransverseHorizDirection 1)|)+
    |G x|+|L₀ x|/R
  have cost : Wraw=W := by unfold Wraw;rw [eq 0,eq 1];rfl
  change R*|rem.1|≤12*(H*H*κ)*Wraw+H*ε*U₀ ∧ R*|rem.2|≤12*(H*H*κ)*Wraw+H*ε*U₀ at m
  rw [cost] at m
  have M (s:ℝ) (b:s≤12*(H*H*κ)*W+H*ε*U₀) :
      s≤12*(B*B*κ)*W+B*ε*|U₀| := by
    have bs : H*H≤B*B := mul_le_mul HB HB H0 (H0.trans HB)
    have wn : 0≤W := by unfold W;positivity
    rw [abs_of_nonneg Upos]
    exact b.trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bs κ0) (by norm_num)) wn)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right HB ε0) Upos))
  refine ⟨?_,?_,?_,?_⟩
  · intro u hu
    rcases (show u=(1,0)∨u=(0,1) from by simpa only [mem_insert_iff,mem_singleton_iff] using hu) with p|p
    · rw [p];exact (phi 0).trans (mul_le_mul_of_nonneg_right HB wave0)
    · rw [p];exact (phi 1).trans (mul_le_mul_of_nonneg_right HB wave0)
  · exact helicity.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg z0.le _)) (by positivity))
  · exact M _ m.1
  · exact M _ m.2

end
end EMClassification
#print axioms EMClassification.norm_actual_true_normalized_plane_Maxwell_receipts_for_Stokes
