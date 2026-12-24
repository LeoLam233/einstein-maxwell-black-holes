import integration_tod3.PairedFluxActualOuterSameUnitPCRate
import integration_tod3.RestActualQuantitativeErnstMassDilation

/-! C30R L4475,4515. These are the original normalized four real
slots of reciprocal and ratio and their true ordinary first jets.
The constants are common for every point, not ray-dependent. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function RestHarmonic RestNewton Tod4
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 19000000

def ActualOuterErnstFourRealPrices (E Φ : SpaceModel→ℂ) (_β : ℂ) (A : ℝ) (x : SpaceModel) : Prop :=
  let r := ‖x‖
  let l := 1+Real.log r
  let Pc := actualWeakErnstP E
  let Cc := actualWeakErnstC E Φ
  let P := fun y=>(Pc y).re
  let b := fun y=> -(Pc y).im
  let a := fun y=>(Cc y).re
  let j := fun y=>(Cc y).im
  |P x-r|≤A*l ∧ |b x|≤A*l ∧ |a x|≤A ∧ |j x|≤A ∧
  ∀ i : Ix3,
    let e := endUnitAxis i
    |graphDir e P x-x i/r|≤A*l/r ∧ |graphDir e b x|≤A*l/r ∧
    |graphDir e a x|≤A*l/r^2 ∧ |graphDir e j x|≤A*l/r^2

theorem actual_outer_same_unit_log_reciprocal_ratio_four_real_slots
    (E Φ : SpaceModel→ℂ) (β : ℂ) (K : ℝ) (x : SpaceModel)
    (r₁ : 1≤‖x‖) (K₀ : 0≤K)
    (small : K*(1+Real.log ‖x‖)/‖x‖≤1/2)
    (Ed : DifferentiableAt ℝ E x) (Φd : DifferentiableAt ℝ Φ x)
    (rate : restActualComplexCriticalFirstAt E Φ 2 β K x) :
    ActualOuterErnstFourRealPrices E Φ β (2+2*‖β‖+16*K+12*(1+‖β‖)*K) x := by
  let r := ‖x‖
  let l := 1+Real.log r
  let η := K*l/r
  let A := 2+2*‖β‖+16*K+12*(1+‖β‖)*K
  let Pc := actualWeakErnstP E
  let Cc := actualWeakErnstC E Φ
  let U := actualWeakErnstU E
  let P := fun y=>(Pc y).re
  let b := fun y=> -(Pc y).im
  let a := fun y=>(Cc y).re
  let j := fun y=>(Cc y).im
  have rp : 0<r := zero_lt_one.trans_le r₁
  have l1 : 1≤l := by unfold l; linarith only [Real.log_nonneg r₁]
  have l0 : 0≤l := zero_le_one.trans l1
  have pc := actual_outer_same_unit_critical_log_produces_P_C_rate E Φ β K x r₁ K₀ small Ed Φd rate
  obtain ⟨U0,Q,R,J⟩ := pc
  have U0' : U x≠0 := U0
  have Udiff : DifferentiableAt ℝ U x := by
    have H : U=(fun y=>(2:ℝ)⁻¹ • ((1:ℂ)-E y)) := by
      funext y
      unfold U actualWeakErnstU
      rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,div_eq_mul_inv,mul_comm]
    rw [H]
    exact (Ed.const_sub (1:ℂ)).const_smul ((2:ℝ)⁻¹)
  have Pd : DifferentiableAt ℝ Pc x := (Udiff.inv U0').sub_const 1
  have Cd : DifferentiableAt ℝ Cc x := by
    change DifferentiableAt ℝ (fun y=>Φ y/U y) x
    simp only [div_eq_mul_inv]
    exact Φd.mul (Udiff.inv U0')
  have Ak : 16*K≤A := by
    unfold A
    nlinarith only [norm_nonneg β,K₀,mul_nonneg (show 0≤1+‖β‖ by positivity) K₀]
  have Ak2 : 12*(1+‖β‖)*K≤A := by
    unfold A
    linarith only [norm_nonneg β,K₀]
  have rem : ‖Pc x+1-(r:ℂ)‖≤2*K*l := by
    have L : Pc x+1-(r:ℂ)=(r:ℂ)*((Pc x+1)/(r:ℂ)-1) := by
      field_simp [Complex.ofReal_ne_zero.mpr rp.ne']
    rw [L,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
    refine (mul_le_mul_of_nonneg_left Q rp.le).trans_eq ?_
    change r*(2*(K*l/r))=2*K*l
    field_simp [rp.ne']
  have pval : |P x-r|≤A*l := by
    have B := (Complex.abs_re_le_norm (Pc x+1-(r:ℂ))).trans rem
    simp only [Complex.sub_re,Complex.add_re,Complex.one_re,Complex.ofReal_re] at B
    have Q' := abs_sub ((Pc x).re+1-r) 1
    rw [abs_one,show (Pc x).re+1-r-1=P x-r by unfold P; ring] at Q'
    have M : 2*K+1≤A := by
      unfold A
      nlinarith only [K₀,norm_nonneg β,mul_nonneg (show 0≤1+‖β‖ by positivity) K₀]
    have T := mul_le_mul_of_nonneg_right M l0
    nlinarith only [B,Q',T,l1]
  have bval : |b x|≤A*l := by
    have B := (Complex.abs_im_le_norm (Pc x+1-(r:ℂ))).trans rem
    simp only [Complex.sub_im,Complex.add_im,Complex.one_im,Complex.ofReal_im,add_zero,sub_zero] at B
    change |-(Pc x).im|≤_
    rw [abs_neg]
    exact B.trans (by nlinarith only [mul_le_mul_of_nonneg_right Ak l0,mul_nonneg K₀ l0])
  have Cval : ‖Cc x‖≤A := by
    have T := norm_add_le (Cc x-β) β
    rw [sub_add_cancel] at T
    have B := mul_le_mul_of_nonneg_left small (show 0≤2*(1+‖β‖) by positivity)
    unfold A
    nlinarith only [T,R,B,norm_nonneg β,K₀,mul_nonneg (show 0≤1+‖β‖ by positivity) K₀]
  change |P x-r|≤A*l ∧ |b x|≤A*l ∧ |a x|≤A ∧ |j x|≤A ∧ _
  refine ⟨pval,bval,(Complex.abs_re_le_norm _).trans Cval,(Complex.abs_im_le_norm _).trans Cval,fun i=>?_⟩
  let e := endUnitAxis i
  have VP := actual_outer_complex_written_direction_projects Pc x e Pd
  have VC := actual_outer_complex_written_direction_projects Cc x e Cd
  have vb : graphDir e b x= -((fderiv ℝ Pc x) e).im := by
    have c := (Complex.imCLM.hasFDerivAt.comp x Pd.hasFDerivAt).neg.fderiv
    unfold graphDir
    change fderiv ℝ b x=_ at c
    rw [c]
    rfl
  have AT : 16*η≤A*l/r := by
    have V := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Ak l0) rp.le
    unfold η
    calc
      _=16*K*l/r := by ring
      _≤_ := V
  have QT : 12*(1+‖β‖)*η/r≤A*l/r^2 := by
    unfold η
    apply (le_div_iff₀ (sq_pos_of_pos rp)).mpr
    suffices S : 12*(1+‖β‖)*(K*l/r)/r*r^2=12*(1+‖β‖)*K*l by
      rw [S]
      exact mul_le_mul_of_nonneg_right Ak2 l0
    field_simp [rp.ne']
  have HB := (J i).1
  have HC : ‖(r:ℂ)*(fderiv ℝ Cc x) e‖≤12*(1+‖β‖)*η := (J i).2
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp] at HC
  have HCnorm : ‖(fderiv ℝ Cc x) e‖≤12*(1+‖β‖)*η/r := by
    apply (le_div_iff₀ rp).mpr
    simpa only [mul_comm r] using HC
  change |graphDir e P x-x i/r|≤A*l/r ∧ |graphDir e b x|≤A*l/r ∧
    |graphDir e a x|≤A*l/r^2 ∧ |graphDir e j x|≤A*l/r^2
  refine ⟨?_,?_,?_,?_⟩
  · have V := (Complex.abs_re_le_norm ((fderiv ℝ Pc x) e-(x i/r:ℝ))).trans HB
    rw [Complex.sub_re,Complex.ofReal_re,VP.1] at V
    exact V.trans AT
  · have I := (Complex.abs_im_le_norm ((fderiv ℝ Pc x) e-(x i/r:ℝ))).trans HB
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at I
    rw [vb,abs_neg]
    exact I.trans AT
  · rw [show graphDir e a x=((fderiv ℝ Cc x) e).re from VC.1.symm]
    exact ((Complex.abs_re_le_norm _).trans HCnorm).trans QT
  · rw [show graphDir e j x=((fderiv ℝ Cc x) e).im from VC.2.symm]
    exact ((Complex.abs_im_le_norm _).trans HCnorm).trans QT

theorem actual_original_unit_Ernst_four_log_slots_on_the_whole_tail
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (Q : RestActualNormalizedTwistOnChart C τ)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (M : ℝ) (M₀ : 0<M) (mass : L.coefficient (.inl (0,0))=2*M) :
    let C₁ := C.toActualMassUnits M M₀
    let T₁ := Q.toActualMassUnits M M₀
    let E := fun y=>C₁.ernst T₁.ψ (restTimeWrittenSlice (τ/M) y)
    let Φ := fun y=>C₁.complexPotential (restTimeWrittenSlice (τ/M) y)
    let β := ((L.coefficient (.inr false):ℂ)+Complex.I*(L.coefficient (.inr true):ℂ))/(M:ℂ)
    ∃ R≥1,∃ A≥1,∀ x : SpaceModel,R<‖x‖→ActualOuterErnstFourRealPrices E Φ β A x := by
  intro C₁ T₁ E Φ β
  obtain ⟨R,R₁,K,K₀,J⟩ := rest_actual_same_unit_Ernst_complex_log_first L Q tail M M₀ mass
  have P := rest_actual_log_over_radius_zero.const_mul K
  simp only [mul_zero] at P
  obtain ⟨S,PS⟩ := eventually_atTop.1 (P.eventually_le_const (by norm_num : (0:ℝ)<1/2))
  refine ⟨max R S,R₁.trans (le_max_left _ _),2+2*‖β‖+16*K+12*(1+‖β‖)*K,?_,?_⟩
  · have Q : 0≤12*(1+‖β‖)*K := by positivity
    linarith only [K₀,norm_nonneg β,Q]
  · intro x hx
    obtain ⟨dE,dΦ,H⟩ := J x ((le_max_left _ _).trans_lt hx)
    have half : K*(1+Real.log ‖x‖)/‖x‖≤1/2 := by
      have H := PS _ ((le_max_right _ _).trans hx.le)
      simpa only [←mul_div_assoc] using H
    exact actual_outer_same_unit_log_reciprocal_ratio_four_real_slots E Φ β K x
      (R₁.trans ((le_max_left _ _).trans hx.le)) K₀ half dE dΦ H

#print axioms actual_outer_same_unit_log_reciprocal_ratio_four_real_slots
#print axioms actual_original_unit_Ernst_four_log_slots_on_the_whole_tail
end
end EMClassification.Tod3.SwitchedFlux
