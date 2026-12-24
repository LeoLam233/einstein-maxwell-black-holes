import integration_tod3.StationaryActualLocalPhysicalOutput

/-! The prescribed identity-parameter primitive s=1. A fixed
closed basic shift is added to the explicit polynomial family.
The physically proved neighbouring s≠1 values imply zero of
the very same rational residual at s=1. There is no extra
coordinate covariance theorem or limit exchange. -/
namespace EMClassification.Tod3.StationaryTransform
open Set Filter StationaryRicci Tod4
open scoped Topology ContDiff Polynomial BigOperators
noncomputable section

def actualRealElectrovacResidual (g : Cov2) (P Q : SpaceTimeModel→Two) (x : SpaceTimeModel) : R4 :=
  Matrix.of (fun i j=>ricci g x i j-2*(emStress g (readRealTwo P) x i j+emStress g (readRealTwo Q) x i j))

theorem actual_registered_residual_is_real_physical
    (g : Cov2) (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (wp : SpaceTimeModel→ℝ→V4) (t : ℝ) (x : SpaceTimeModel)
    (nz : chiAngle (U x) t≠0) :
    let w := registeredParamAnglePrimitive wp
    registeredParamResidual g U Φ F H wp x (Real.cos t)=
      actualRealElectrovacResidual (registeredAngleMetric g U w t)
        (registeredAngleFirst U Φ F H w t) (registeredAngleSecond U H w t) x := by
  let p := registeredParamMetric g U wp (Real.cos t)
  let w := registeredParamAnglePrimitive wp
  let P := registeredAngleFirst U Φ F H w t
  let Q := registeredAngleSecond U H w t
  let P₀ := fun y=>registeredParamFirstComplex U Φ F H wp y (Real.cos t)
  let Q₀ := fun y=>registeredParamSecondNoAmplitude U H wp y (Real.cos t)
  obtain ⟨m,eP,eQ⟩ := actual_registered_angle_as_parameter g U Φ F H wp t x
  have h₁ : readRealTwo P₀ x=readRealTwo P x := congrArg (fun M : Two=>complexReMatrix M) eP
  have h₂ : readRealTwo Q x=scaledPhysicalForm (Real.sin t) (readRealTwo Q₀) x := by
    ext i j
    have e := congrArg (fun M : Two=>M i j) (eQ nz)
    change Q x i j=(Real.sin t:ℂ)*Q₀ x i j at e
    change (Q x i j).re=Real.sin t*(Q₀ x i j).re
    rw [e,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re]
  ext i j
  change ricci p x i j-2*(emStress p (readRealTwo P₀) x i j+
      (1-(Real.cos t)^2)*emStress p (readRealTwo Q₀) x i j)=
    ricci (registeredAngleMetric g U w t) x i j-2*(emStress (registeredAngleMetric g U w t) (readRealTwo P) x i j+
      emStress (registeredAngleMetric g U w t) (readRealTwo Q) x i j)
  have mp : registeredAngleMetric g U w t=p := m.symm
  have Pstress : emStress p (readRealTwo P₀) x i j=emStress p (readRealTwo P) x i j := by
    simp only [emStress,raiseTwo,h₁]
  have Qstress : emStress p (readRealTwo Q) x i j=
      emStress p (scaledPhysicalForm (Real.sin t) (readRealTwo Q₀)) x i j := by
    simp only [emStress,raiseTwo,h₂]
  have a2 : (Real.sin t)^2=1-(Real.cos t)^2 := by nlinarith [Real.sin_sq_add_cos_sq t]
  rw [mp,Pstress,Qstress,actual_emStress_scale_field,a2]

set_option maxHeartbeats 1200000 in
theorem actual_rotation_for_unit_basic_primitive
    (Ω : Set SpaceTimeModel) (g : Cov2) (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (P : ActualOriginalRotationChart Ω g E Φ F H) (v : SpaceTimeModel→V4)
    (vS : ∀ i,ContDiffOn ℝ ∞ (fun y=>v y i) Ω)
    (v₀ : ∀ y∈Ω,v y 0=0)
    (vC : ∀ y∈Ω,dOne (dChartOne (fun z=>realToComplexSlot (v z)) y)=0)
    (x : SpaceTimeModel) (hx : x∈Ω) :
    ActualRotationAt g E Φ F H (fun _=>v) 0 x := by
  let U := originalU E
  let Dp := registeredAngleDenPoly U
  let DP := Dp.polynomial x
  let O := P.ernst.isOpen
  obtain ⟨W⟩ := actual_create_canonical_primitive Ω g E H P.ernst
  let wp : SpaceTimeModel→ℝ→V4 := fun y s i=>W.parameter y s i+v y i
  let w := registeredParamAnglePrimitive wp
  let D := registeredAngleD U
  let p := registeredAngleMetric g U w
  let P₁ := registeredAngleFirst U Φ F H w
  let P₂ := registeredAngleSecond U H w
  let Q := registeredParamResidual g U Φ F H wp x
  have zeroW : w 0=v := by
    funext y i
    change registeredPrimitive W.zero W.half y (Real.cos 0) i+v y i=v y i
    rw [Real.cos_zero,actual_registered_primitive_zero,Pi.zero_apply,zero_add]
  have hU (y : SpaceTimeModel) (hy : y∈Ω) : ContDiffAt ℝ ∞ U y :=
    ((actual_originalU_smooth_on Ω E P.ernst.ernstSmooth) y hy).contDiffAt (O.mem_nhds hy)
  have hQ := actualMatrix_inverse_coefficient_contDiffOn Ω g P.gSmooth (fun y hy=>(P.gNeg y hy).ne)
  have wNorm (y : SpaceTimeModel) (hy : y∈Ω) (s : ℝ) : wp y s 0=1-Dp.eval y s := by
    have N : W.parameter y s 0=1-Dp.eval y s := W.normal y hy s
    unfold wp
    rw [N,v₀ y hy,add_zero]
  have wr (i : Ix) : RationalJetOn Dp Ω ∞ (fun y s=>wp y s i) :=
    actual_ratJetOn_add Dp Ω ∞ ((actual_canonical_primitive_reads Ω U H O W x hx).2.2.2.2.2 i)
      (actual_ratJetOn_chart Dp Ω ∞ _ (fun y hy=>(vS i y hy).contDiffAt (O.mem_nhds hy)))
  have qr (i j : Ix) : OverPolynomial DP (fun s=>Q s i j) :=
    actual_registered_residual_param_rational g U Φ F H wp Ω O hU
      (fun y hy=>(P.phiSmooth y hy).contDiffAt (O.mem_nhds hy))
      (fun a b y hy=>(P.FSmooth a b y hy).contDiffAt (O.mem_nhds hy))
      (fun a b y hy=>(P.ernst.Hsmooth a b y hy).contDiffAt (O.mem_nhds hy))
      P.gSmooth hQ (fun y hy=>isUnit_iff_ne_zero.mpr (P.gNeg y hy).ne) wr wNorm x hx i j
  have wS (u : ℝ) (i : Ix) : ContDiffOn ℝ ∞ (fun y=>w u y i) Ω :=
    (actual_parameterPrimitive_smooth_at Ω U H W (Real.cos u) i).add (vS i)
  have wT (u : ℝ) (y : SpaceTimeModel) (hy : y∈Ω) : w u y 0=1-D u y := by
    have e := wNorm y hy (Real.cos u)
    change wp y (Real.cos u) 0=1-(registeredAngleDenPoly U).eval y (Real.cos u) at e
    rw [actual_registered_den_poly_eval] at e
    exact e
  have wC (u : ℝ) (y : SpaceTimeModel) (hy : y∈Ω) :
      dOne (dChartOne (fun z=>realToComplexSlot (w u z)) y)=registeredPrimitiveTheta U H (Real.cos u) y := by
    have writing : (fun z=>realToComplexSlot (w u z))=
      (fun z=>realToComplexSlot (fun i=>W.parameter z (Real.cos u) i+1*v z i)) := by
      funext z i
      change ((W.parameter z (Real.cos u) i+v z i:ℝ):ℂ)=_
      simp only [realToComplexSlot,one_mul]
    have C : dOne (dChartOne (fun z=>realToComplexSlot (W.parameter z (Real.cos u))) y)=
      registeredPrimitiveTheta U H (Real.cos u) y := W.curl y hy (Real.cos u)
    rw [writing]
    funext i j
    rw [actual_complex_chart_exterior_add_real_scale (fun z=>W.parameter z (Real.cos u)) v 1 y
      (fun a=>(((actual_parameterPrimitive_smooth_at Ω U H W (Real.cos u) a) y hy).contDiffAt
        (O.mem_nhds hy)).differentiableAt (by simp))
      (fun a=>((vS a y hy).contDiffAt (O.mem_nhds hy)).differentiableAt (by simp)),C,vC y hy]
    simp
  have phys (u : ℝ) (hu : Real.cos u≠1) (nz : chiAngle (U x) u≠0) :
      Q (Real.cos u)=0 := by
    have e := (actual_rotation_for_prescribed_nonunit_parameter Ω g E Φ F H P (w u) u hu
      (wS u) (wT u) (wC u) x hx nz).1.2.1
    unfold Q
    rw [actual_registered_residual_is_real_physical g U Φ F H wp u x nz]
    ext i j
    change ricci (p u) x i j-
      2*(emStress (p u) (readRealTwo (P₁ u)) x i j+emStress (p u) (readRealTwo (P₂ u)) x i j)=0
    exact sub_eq_zero.mpr (e i j)
  have z0 : chiAngle (U x) 0=1 := (actual_angle_zero_coefficients (U x) 0 0 0).1
  have n0 : chiAngle (U x) 0≠0 := by rw [z0]; exact one_ne_zero
  have e0 : ∀ᶠ u in 𝓝 (0:ℝ),chiAngle (U x) u≠0 :=
    (actual_chiAngle_derivative (U x) 0).continuousAt.eventually (isOpen_compl_singleton.mem_nhds n0)
  obtain ⟨ε,hε,hN⟩ := Metric.eventually_nhds_iff.mp e0
  obtain ⟨b,hb,hb1⟩ := actual_cos_nonconstant_on_open_interval 0 ε hε
  have χb : chiAngle (U x) b≠0 := by
    apply hN
    rw [Real.dist_eq,sub_zero,abs_lt]
    simpa only [zero_sub,zero_add,mem_Ioo] using hb
  have b1 : Real.cos b≠1 := by simpa only [Real.cos_zero] using hb1
  have e1 := (actual_chiAngle_derivative (U x) b).continuousAt.eventually (isOpen_compl_singleton.mem_nhds χb)
  have e2 := Real.continuous_cos.continuousAt.eventually (isOpen_compl_singleton.mem_nhds b1)
  have Den (u : ℝ) : DP.eval (Real.cos u)=D u x := by
    unfold DP Dp
    rw [←actual_jetPoly_eval_polynomial,actual_registered_den_poly_eval]
    rfl
  have Q0 : Q (Real.cos 0)=0 := by
    ext i j
    have read : ∀ᶠ u in 𝓝 b,Q (Real.cos u) i j=0 := (e1.and e2).mono (fun u h=>
      congrArg (fun M : R4=>M i j) (phys u h.2 h.1))
    have Db : DP.eval (Real.cos b)≠0 := by rw [Den]; exact (Complex.normSq_pos.mpr χb).ne'
    have D0 : DP.eval (Real.cos 0)≠0 := by rw [Den]; exact (Complex.normSq_pos.mpr n0).ne'
    exact actual_rational_continuation_at_angle DP (fun s=>Q s i j) b Db (qr i j) read (Real.cos 0) D0
  have real0 := (actual_registered_residual_is_real_physical g U Φ F H wp 0 x n0).symm.trans Q0
  have E0 (i j : Ix) : ricci (p 0) x i j=
      2*(emStress (p 0) (readRealTwo (P₁ 0)) x i j+emStress (p 0) (readRealTwo (P₂ 0)) x i j) :=
    sub_eq_zero.mp (congrArg (fun M : R4=>M i j) real0)
  have reads (y : SpaceTimeModel) (hy : y∈Ω) :=
    let J := Classical.choose (P.ernst.frame y hy)
    let hJ := (Classical.choose_spec (P.ernst.frame y hy)).1
    let hMet := (Classical.choose_spec (P.ernst.frame y hy)).2
    let cy : chiAngle (U y) 0≠0 := by rw [(actual_angle_zero_coefficients (U y) 0 0 0).1]; exact one_ne_zero
    actual_registered_pair_Maxwell_from_original Ω O g E Φ F H w 0 y hy cy J hJ hMet
      (fun z hz=>((P.ernst.ernstSmooth z hz).contDiffAt (O.mem_nhds hz)).of_le (by simp))
      (fun z hz=>((P.phiSmooth z hz).contDiffAt (O.mem_nhds hz)).of_le (by simp))
      (fun z hz i=>((wS 0 i z hz).contDiffAt (O.mem_nhds hz)).differentiableAt (by simp)) (wT 0) (wC 0)
      P.gNeg (fun i j=>((P.FSmooth i j y hy).contDiffAt (O.mem_nhds hy)).differentiableAt (by simp))
      (fun i j=>((P.ernst.Hsmooth i j y hy).contDiffAt (O.mem_nhds hy)).differentiableAt (by simp))
      P.Fskew P.ernst.Hskew P.Fdual P.ernst.Hdual (P.Fclosed y hy) (P.ernst.Hclosed y hy)
      P.Fcontract P.ernst.Hcontract
  have eO : ∀ᶠ y in 𝓝 x,y∈Ω := O.mem_nhds hx
  have M₁ := actual_readReal_Maxwell_from_dual_closed (p 0) (P₁ 0) x
    (reads x hx).1.1 (reads x hx).1.2.1 (eO.mono (fun y hy=>(reads y hy).1.2.2.1))
  have M₂ := actual_readReal_Maxwell_from_dual_closed (p 0) (P₂ 0) x
    (reads x hx).2.1 (reads x hx).2.2.1 (eO.mono (fun y hy=>(reads y hy).2.2.2.1))
  have neg := (actual_registered_regular_domain g U w Ω O 0
    (fun y hy=>(hU y hy).differentiableAt (by simp)) P.gNeg (wT 0)).2 x ⟨hx,n0⟩
  have out : ActualRotationAt g E Φ F H w 0 x :=
    ⟨⟨neg,E0,M₁.1,M₁.2,M₂.1,M₂.2⟩,(reads x hx).1.2.2.2,(reads x hx).2.2.2.2⟩
  exact actualRotationAt_transfer_primitive g E Φ F H w (fun _=>v) 0 x zeroW out

#print axioms actual_registered_residual_is_real_physical
#print axioms actual_rotation_for_unit_basic_primitive
end
end EMClassification.Tod3.StationaryTransform

