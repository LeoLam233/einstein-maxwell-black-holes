import TOD4_GRAPH_ACTUAL_OUTER_SUPERCRITICAL_SOURCE_LOG_ABSORPTION
import TOD4_GRAPH_ACTUAL_OUTER_CONFORMAL_FIRST_JET_R4

/-! The stress and growing-seed estimates use the final graph's
actual Cartesian covector. Its native height's exact first Newton
jet and its preliminary second jet already suffice. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function EMClassification.Tod4 EMClassification.Tod3.RestNewton EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem actual_the_same_original_harmonic_height_and_its_true_Newton_term_pay_the_final_cartesian_tilt_and_its_preliminary_derivative
    (v σ:SpaceModel→ℝ) (θ V:SpaceModel→Ix3→ℝ)
    (S R B A:ℝ) (R1:1≤R) (SR:S<R) (B0:0≤B) (A0:0≤A) (n:ℕ)
    (vS:ContDiffOn ℝ ∞ v {x:SpaceModel|S<‖x‖})
    (vJ:RestActualExteriorFirstJetRate v (1/2:ℝ))
    (src:∀x:SpaceModel,2*R<‖x‖→
      |graphCoreLaplacian v x|≤B*((1+Real.log ‖x‖)^n*‖x‖^(-(7/2):ℝ)))
    (actual:∀x:SpaceModel,2*R<‖x‖→∀i,V x i=σ x*(graphDir (endUnitAxis i) v x+θ x i))
    (own:∀x:SpaceModel,2*R<‖x‖→
      DifferentiableAt ℝ σ x ∧ |σ x|≤A ∧
      (∀j,|actualGraphAxisDerivative j σ x|≤A*‖x‖^(-(1/2):ℝ)) ∧
      ∀i,DifferentiableAt ℝ (fun y=>θ y i) x ∧
        |θ x i|≤A*‖x‖^(-(2:ℝ)+1/24) ∧
        ∀j,|actualGraphAxisDerivative j (fun y=>θ y i) x|≤A*‖x‖^(-(3:ℝ)+1/24))
    (preliminary:∀x:SpaceModel,2*R<‖x‖→∀i j,
      |actualGraphAxisDerivative j (graphDir (endUnitAxis i) v) x|≤A*‖x‖^(-(5/2:ℝ)+1/24)) :
    (let μ:=actualRestCriticalCoefficient (restOuterFilledTail R v)
      ∃C≥0,∀x:SpaceModel,2*R<‖x‖→
        |v x-μ*‖x‖⁻¹|≤C*‖x‖^(-(4/3:ℝ)) ∧
        ∀i:Ix3,|graphDir (endUnitAxis i) v x+μ*‖x‖^(-3:ℝ)*x i|≤C*‖x‖^(-(7/3:ℝ))) ∧
    ∃ Rv≥1,∃ Bv≥0,∀x:SpaceModel,Rv<‖x‖→
      (∀i:Ix3,DifferentiableAt ℝ (fun y=>V y i) x) ∧
      (∀i:Ix3,|V x i|≤Bv*‖x‖^(-(2:ℝ)+1/24)) ∧
      ∀i j:Ix3,|actualGraphAxisDerivative j (fun y=>V y i) x|≤Bv*‖x‖^(-(5/2:ℝ)+1/24) := by
  have Newton:=actualGraph_outer_Newton_same_height_from_log_source v S R B R1 SR B0 n vS vJ src
  refine ⟨Newton,?_⟩
  let μ:=actualRestCriticalCoefficient (restOuterFilledTail R v)
  obtain ⟨C,C0,N⟩:=Newton
  let P:=C+|μ|+A
  let Bv:=A*(P+2*A)
  have P0:0≤P:=by positivity
  have b0:0≤Bv:=by positivity
  refine ⟨2*R,by linarith only [R1],Bv,b0,?_⟩
  intro x far
  let r:=‖x‖
  have r1:1≤r:=by dsimp [r]; linarith only [far,R1]
  have rp:0<r:=zero_lt_one.trans_le r1
  have xSite:x∈{y:SpaceModel|S<‖y‖}:=by change S<‖x‖; linarith only [SR,R1,far]
  have op:IsOpen {y:SpaceModel|S<‖y‖}:=isOpen_lt continuous_const continuous_norm
  have openR:IsOpen {y:SpaceModel|2*R<‖y‖}:=isOpen_lt continuous_const continuous_norm
  obtain ⟨σd,σb,σj,θj⟩:=own x far
  let W:=fun i y=>graphDir (endUnitAxis i) v y+θ y i
  have vd(i:Ix3):DifferentiableAt ℝ (graphDir (endUnitAxis i) v) x:=by
    have v2 : ContDiffOn ℝ 2 v {y:SpaceModel|S<‖y‖}:=vS.of_le (by simp)
    have Ds:ContDiffOn ℝ 1 (graphDir (endUnitAxis i) v) {y:SpaceModel|S<‖y‖}:=
      (v2.fderiv_of_isOpen op (m:=1) (by norm_num)).clm_apply contDiffOn_const
    exact ((Ds x xSite).contDiffAt (op.mem_nhds xSite)).differentiableAt (by simp)
  have wd(i:Ix3):DifferentiableAt ℝ (W i) x:=(vd i).add (θj i).1
  have germ(i:Ix3):(fun y=>V y i)=ᶠ[𝓝 x](fun y=>σ y*W i y):=
    (openR.eventually_mem far).mono (fun y hy=>actual y hy i)
  have base(i:Ix3):|graphDir (endUnitAxis i) v x|≤(C+|μ|)*r^(-2:ℝ) := by
    let a:=graphDir (endUnitAxis i) v x
    let z:=μ*r^(-3:ℝ)*x i
    have zbound : |z| ≤ |μ| * r^(-2:ℝ) := by
      have Xi:|x i|≤r:=by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      have Pow : r^(-3:ℝ)*r=r^(-2:ℝ):=by
        calc
          _=r^(-3:ℝ)*r^(1:ℝ):=congrArg (fun s=>r^(-3:ℝ)*s) (Real.rpow_one r).symm
          _=r^(-2:ℝ):=by rw [←Real.rpow_add rp];norm_num
      change |μ*r^(-3:ℝ)*x i|≤_
      rw [abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg rp.le _),mul_assoc]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Xi (Real.rpow_nonneg rp.le _)) (abs_nonneg _)).trans_eq
        (congrArg (fun t:ℝ=>|μ| * t) Pow)
    have rem : |a+z|≤C*r^(-2:ℝ):=
      ((N x far).2 i).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le r1 (by norm_num)) C0)
    calc
      |a|=|(a+z)-z|:=by rw [add_sub_cancel_right]
      _≤|a+z|+|z|:=abs_sub _ _
      _≤C*r^(-2:ℝ)+ |μ| * r^(-2:ℝ):=add_le_add rem zbound
      _=(C+|μ|)*r^(-2:ℝ):=by ring
  have wcost(i:Ix3):|W i x|≤P*r^(-(2:ℝ)+1/24):=by
    have M0:0≤C+|μ|:=by positivity
    have av:|graphDir (endUnitAxis i) v x|≤(C+|μ|)*r^(-(2:ℝ)+1/24):=
      (base i).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le r1 (by norm_num)) M0)
    calc
      _≤|graphDir (endUnitAxis i) v x|+|θ x i|:=abs_add_le _ _
      _≤(C+|μ|)*r^(-(2:ℝ)+1/24)+A*r^(-(2:ℝ)+1/24):=add_le_add av (θj i).2.1
      _=_:=by dsimp [P];ring
  have wder(i j:Ix3):|actualGraphAxisDerivative j (W i) x|≤(2*A)*r^(-(5/2:ℝ)+1/24):=by
    have read:actualGraphAxisDerivative j (W i) x=
        actualGraphAxisDerivative j (graphDir (endUnitAxis i) v) x+
        actualGraphAxisDerivative j (fun y=>θ y i) x := by
      unfold W actualGraphAxisDerivative chartDirectional
      rw [fderiv_fun_add (vd i) (θj i).1,ContinuousLinearMap.add_apply]
    have th:=((θj i).2.2 j).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le r1 (by norm_num : -(3:ℝ)+1/24≤-(5/2:ℝ)+1/24)) A0)
    rw [read]
    calc
      _≤_:=abs_add_le _ _
      _≤A*r^(-(5/2:ℝ)+1/24)+A*r^(-(5/2:ℝ)+1/24):=add_le_add (preliminary x far i j) th
      _=_:=by ring
  have bL:A*P≤Bv:=mul_le_mul_of_nonneg_left (by linarith only [A0]) A0
  refine ⟨fun i=>(σd.mul (wd i)).congr_of_eventuallyEq (germ i),?_,?_⟩
  · intro i
    rw [actual x far i,abs_mul]
    exact (mul_le_mul σb (wcost i) (abs_nonneg _) A0).trans
      (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right bL (Real.rpow_nonneg rp.le _))
  · intro i j
    have read:actualGraphAxisDerivative j (fun y=>V y i) x=
        actualGraphAxisDerivative j σ x*W i x+σ x*actualGraphAxisDerivative j (W i) x := by
      unfold actualGraphAxisDerivative chartDirectional
      rw [(germ i).fderiv_eq,fderiv_fun_mul σd (wd i)]
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    rw [read]
    calc
      _≤|actualGraphAxisDerivative j σ x*W i x|+|σ x*actualGraphAxisDerivative j (W i) x|:=abs_add_le _ _
      _≤(A*r^(-(1/2):ℝ))*(P*r^(-(2:ℝ)+1/24))+A*((2*A)*r^(-(5/2:ℝ)+1/24)):=by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul (σj j) (wcost i) (abs_nonneg _) (by positivity))
          (mul_le_mul σb (wder i j) (abs_nonneg _) A0)
      _=Bv*r^(-(5/2:ℝ)+1/24):=by
        have h:r^(-(1/2):ℝ)*r^(-(2:ℝ)+1/24)=r^(-(5/2:ℝ)+1/24):=by
          rw [←Real.rpow_add rp]
          norm_num
        rw [show (A*r^(-(1/2):ℝ))*(P*r^(-(2:ℝ)+1/24))=(A*P)*(r^(-(1/2):ℝ)*r^(-(2:ℝ)+1/24)) by ring,h]
        dsimp [Bv]
        ring

#print axioms actual_the_same_original_harmonic_height_and_its_true_Newton_term_pay_the_final_cartesian_tilt_and_its_preliminary_derivative
end
end EMClassification.Tod3.C30RSeatFlux
