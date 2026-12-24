import C30RTod5TheTrueHarmonicAnnulusAndHeightAmplitudePreserveItsOwnExactStationaryPressureAndBothWrittenJets
import integration_tod3.RestActualExteriorJetCutBridge
import TOD4_TOD5_GRAPH_ACTUAL_REAL_ORDER_TWO_LOG_SLOT_SCALED_FRECHET_JETS_R3
import TOD4_GRAPH_ACTUAL_OUTER_NONCIRCULAR_TRUE_DRIFT_R2

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak Tod3.RestNewton
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

/-- From the true half-order height and its already paid first jet,
the literal amplitude-normalized heights remain bounded and
genuinely small in the independent slope ball. The multiplier may
be increased before choosing later radii without changing the graph. -/
theorem c30rTod5_the_same_physical_half_order_height_has_one_amplitude_normalized_value_and_first_jet_on_its_true_annuli
    (v:SpaceModel→ℝ)(vInf R:ℝ)(R1:1≤R)
    (vs:∀x:SpaceModel,R<‖x‖→ContDiffAt ℝ ∞ v x)
    (first:RestActualExteriorFirstJetRate (fun x=>v x-vInf) (1/2:ℝ)):
    ∃ T≥2,∃ M≥1,∀ (x:SpaceModel),T<‖x‖→∀ A:ℝ,M≤A→
      let r:=‖x‖
      let ρ:=r/4
      let ε:=A*r^(-(1/2):ℝ)
      let P:=restScaledAnnularMap x ρ
      let w:=fun y=>ε⁻¹*restScaledAnnularCentered v x ρ y
      ContDiffOn ℝ ∞ w (ball (0:SpaceModel) 2) ∧
      ∀ y∈ball (0:SpaceModel) 2,|w y|≤1 ∧ ‖fderiv ℝ w y‖≤(1/2:ℝ) ∧
        ‖actualGraphSpatialLiftSlope w y‖≤(1/2:ℝ):=by
  obtain ⟨R',B,B0,values,slots⟩:=first
  let S:=max R R'
  let T:=2*S
  let M:=1+16*B
  have S1:1≤S:=R1.trans (le_max_left _ _)
  have T2:2≤T:=by dsimp only [T];linarith only [S1]
  have M1:1≤M:=by dsimp only [M];linarith only [B0]
  refine ⟨T,T2,M,M1,?_⟩
  intro x hx A HA r ρ ε P w
  have rp:0<r:=(by norm_num : (0:ℝ)<2).trans_le (T2.trans hx.le)
  have ap:0<A:=zero_lt_one.trans_le (M1.trans HA)
  have e0:0<ε:=mul_pos ap (Real.rpow_pos_of_pos rp _)
  have ρp:0<ρ:=by dsimp only [ρ];positivity
  have xS:S<‖x‖:=by change 2*S<‖x‖ at hx;linarith only [hx,S1]
  have far(y:SpaceModel)(hy:y∈ball (0:SpaceModel) 2):S<‖P y‖:=by
    have p:r/2≤‖P y‖:= (rest_actual_outer_affine_annulus_comparability x y rp hy).1
    change 2*S<r at hx
    linarith only [p,hx]
  have gS:ContDiffOn ℝ ∞ v (restActualExteriorOpen S):=
    fun q h=>(vs q ((le_max_left _ _).trans_lt h)).contDiffWithinAt
  have sm:ContDiffOn ℝ ∞ (v∘P) (ball (0:SpaceModel) 2):=
    gS.comp (rest_actual_scaled_annular_map_contDiff x ρ).contDiffOn (fun y hy=>far y hy)
  refine ⟨contDiffOn_const.mul (sm.sub contDiffOn_const),?_⟩
  intro y hy
  let q:=‖P y‖
  have q0:0<q:=zero_lt_one.trans_le (S1.trans (far y hy).le)
  have rq:r/2≤q:=(rest_actual_outer_affine_annulus_comparability x y rp hy).1
  have rr:r≤2*q:=by linarith only [rq]
  have cmp(b:ℝ)(bp:0≤b):r^b≤2^b*q^b:=by
    rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤2) q0.le]
    exact Real.rpow_le_rpow rp.le rr bp
  have at0:|v x-vInf|≤B*r^(-(1/2):ℝ):=values x ((le_max_right _ _).trans_lt xS)
  have at1:|v (P y)-vInf|≤B*q^(-(1/2):ℝ):=values (P y) ((le_max_right _ _).trans_lt (far y hy))
  have qL:q^(-(1/2):ℝ)≤2*r^(-(1/2):ℝ):=by
    have c:=cmp (1/2) (by norm_num)
    have z:(2:ℝ)^(1/2:ℝ)≤2:=(Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num:(1/2:ℝ)≤1)).trans_eq (Real.rpow_one _)
    rw [Real.rpow_neg q0.le,Real.rpow_neg rp.le]
    refine le_of_mul_le_mul_right (a:=r^(1/2:ℝ)) ?_ (Real.rpow_pos_of_pos rp (1/2:ℝ))
    calc
      _ = r^(1/2:ℝ)/q^(1/2:ℝ):=by rw [div_eq_mul_inv];ring
      _ ≤ 2 :=(div_le_iff₀ (Real.rpow_pos_of_pos q0 _)).2
        (c.trans (mul_le_mul_of_nonneg_right z (Real.rpow_nonneg q0.le _)))
      _ = _:=by field_simp [(Real.rpow_pos_of_pos rp (1/2:ℝ)).ne']
  have hvalue:|w y|≤1:=by
    have hD:|v (P y)-v x|≤(3*B)*r^(-(1/2):ℝ):=by
      calc
        _=|(v (P y)-vInf)-(v x-vInf)|:=by congr 1;ring
        _≤_:= (show |(v (P y)-vInf)-(v x-vInf)|≤|v (P y)-vInf|+|v x-vInf| by
          simpa only [sub_zero,zero_sub,abs_neg] using
            (abs_sub_le (v (P y)-vInf) 0 (v x-vInf))).trans ((add_le_add (at1.trans (mul_le_mul_of_nonneg_left qL B0)) at0).trans_eq (by ring))
    change |ε⁻¹*(v (P y)-v x)|≤1
    rw [abs_mul,abs_of_pos (inv_pos.mpr e0)]
    exact (mul_le_mul_of_nonneg_left hD (inv_nonneg.mpr e0.le)).trans (by
      have u:3*B≤A:=by dsimp only [M] at HA;linarith only [HA,B0]
      have e:0<r^(-(1/2):ℝ):=Real.rpow_pos_of_pos rp _
      dsimp only [ε]
      rw [mul_comm (A*r^(-(1/2):ℝ))⁻¹,←div_eq_mul_inv]
      exact (div_le_one (mul_pos ap e)).2 (mul_le_mul_of_nonneg_right u e.le))
  have fd:DifferentiableAt ℝ v (P y):=(vs _ ((le_max_left _ _).trans_lt (far y hy))).differentiableAt (by simp)
  have md:DifferentiableAt ℝ (restScaledAnnularCentered v x ρ) y:=
    ((fd.hasFDerivAt.comp y (rest_actual_scaled_annular_map_hasFDerivAt x y ρ)).sub
      (hasFDerivAt_const (v x) y)).differentiableAt
  have dw:fderiv ℝ w y=ε⁻¹ • fderiv ℝ (restScaledAnnularCentered v x ρ) y:=
    (md.hasFDerivAt.const_mul ε⁻¹).fderiv
  have read(i:Ix3):fderiv ℝ w y (endUnitAxis i)=ε⁻¹*ρ*fderiv ℝ v (P y) (endUnitAxis i):=by
    rw [dw,_root_.smul_apply,smul_eq_mul]
    have j:=rest_actual_scaled_annular_direction v x y (endUnitAxis i) ρ fd
    change fderiv ℝ (restScaledAnnularCentered v x ρ) y (endUnitAxis i)=ρ*fderiv ℝ v (P y) (endUnitAxis i) at j
    rw [j,mul_assoc]
  have qD:q^(-(3/2):ℝ)≤3*r^(-(3/2):ℝ):=by
    have c:=cmp (3/2) (by norm_num)
    have two:(2:ℝ)^(3/2:ℝ)≤3:=by
      have hp:0<(2:ℝ)^(3/2:ℝ):=by positivity
      have E:((2:ℝ)^(3/2:ℝ))^2=8:=by
        rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
        norm_num
      by_contra n
      have H := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) (le_of_not_ge n) 2
      rw [E] at H
      norm_num at H
    rw [Real.rpow_neg q0.le,Real.rpow_neg rp.le]
    refine le_of_mul_le_mul_right (a:=r^(3/2:ℝ)) ?_ (Real.rpow_pos_of_pos rp (3/2:ℝ))
    calc
      _ = r^(3/2:ℝ)/q^(3/2:ℝ):=by rw [div_eq_mul_inv];ring
      _ ≤ 3 :=(div_le_iff₀ (Real.rpow_pos_of_pos q0 _)).2
        (c.trans (mul_le_mul_of_nonneg_right two (Real.rpow_nonneg q0.le _)))
      _ = _:=by field_simp [(Real.rpow_pos_of_pos rp (3/2:ℝ)).ne']
  have slot(i:Ix3):|fderiv ℝ w y (endUnitAxis i)|≤1/6:=by
    have exactv:graphDir (endUnitAxis i) (fun z=>v z-vInf) (P y)=fderiv ℝ v (P y) (endUnitAxis i):=by
      unfold graphDir
      have hv:fderiv ℝ (fun z=>v z-vInf) (P y)=fderiv ℝ v (P y):=(fd.hasFDerivAt.sub_const vInf).fderiv
      rw [hv]
    have cost:=slots (P y) ((le_max_right _ _).trans_lt (far y hy)) i
    rw [exactv,show -(1/2:ℝ)-1= -(3/2:ℝ) by ring] at cost
    rw [read,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr e0),abs_of_pos ρp]
    have B':|fderiv ℝ v (P y) (endUnitAxis i)|≤3*B*r^(-(3/2):ℝ):=
      cost.trans ((mul_le_mul_of_nonneg_left qD B0).trans_eq (by ring))
    apply (mul_le_mul_of_nonneg_left B' (mul_nonneg (inv_nonneg.mpr e0.le) ρp.le)).trans
    have val:r*r^(-(3/2):ℝ)=r^(-(1/2):ℝ):=by
      calc
        _=r^(1:ℝ)*r^(-(3/2):ℝ):=by rw [Real.rpow_one]
        _=_:=by rw [←Real.rpow_add rp,show (1:ℝ)+ -(3/2)= -(1/2) by ring]
    have exact':ε⁻¹*ρ*(3*B*r^(-(3/2):ℝ))=3*B/(4*A):=by
      change (A*r^(-(1/2):ℝ))⁻¹*(r/4)*(3*B*r^(-(3/2):ℝ))=_
      calc
        _ = (A*r^(-(1/2):ℝ))⁻¹*(3*B/4)*(r*r^(-(3/2):ℝ)):=by ring
        _ = _:=by
          rw [val]
          field_simp [ap.ne',(Real.rpow_pos_of_pos rp (-(1/2):ℝ)).ne'] <;> ring
    rw [exact']
    exact (div_le_iff₀ (by positivity : 0<4*A)).2 (by dsimp only [M] at HA;linarith only [HA,B0])
  have P1(v₀:SpaceModel):‖fderiv ℝ w y v₀‖≤(1/2:ℝ)*‖v₀‖:=by
    conv_lhs => rw [←sum_smul_endUnitAxis v₀,map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑i:Ix3,(1/6:ℝ)*‖v₀‖:=by
        apply Finset.sum_le_sum
        intro i _
        rw [map_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
        have cc:|v₀ i|≤‖v₀‖:=by
          rw [←Real.norm_eq_abs]
          exact PiLp.norm_apply_le v₀ i
        exact ((mul_le_mul cc (slot i) (abs_nonneg _) (norm_nonneg _))).trans_eq (by ring)
      _ = _ := by simp;ring
  have w1:‖fderiv ℝ w y‖≤(1/2:ℝ):=ContinuousLinearMap.opNorm_le_bound _ (by norm_num) P1
  have v1:‖actualGraphSpatialLiftSlope w y‖≤(1/2:ℝ):=by
    let p:=actualGraphSpatialLiftSlope w y
    have p1(i:Ix3):|p i|≤1/6:=by
      have h:p i=fderiv ℝ w y (endUnitAxis i):=by
        unfold p actualGraphSpatialLiftSlope
        rw [endUnitAxis_basis]
        rfl
      rw [h]
      exact slot i
    change ‖p‖≤(1/2:ℝ)
    rw [←sum_smul_endUnitAxis p]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑_i:Ix3,(1/6:ℝ):=by
        apply Finset.sum_le_sum
        intro i _
        have u:‖endUnitAxis i‖=1:=by
          rw [endUnitAxis_basis]
          exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one i
        rw [norm_smul,Real.norm_eq_abs,u,mul_one]
        exact p1 i
      _ = _ := by norm_num
  exact ⟨hvalue,w1,v1⟩

#print axioms c30rTod5_the_same_physical_half_order_height_has_one_amplitude_normalized_value_and_first_jet_on_its_true_annuli
end
end EMClassification.Tod4

