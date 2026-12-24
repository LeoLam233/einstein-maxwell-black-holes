import integration_tod3.RestActualOriginalOrbitGammaTail

namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 SpinClifford RestNewton
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_actual_same_orbitCut_theta_reads_mixed_slot
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (τ : ℝ)
    (x : SpaceModel) (i : Ix3) :
    restActualPhysicalOrbitShift C.metric (restTimeWrittenSlice τ x) i=
      -(C.state τ (.inl (0,i.succ)) x)/(1-C.state τ (.inl (0,0)) x) := by
  unfold restActualPhysicalOrbitShift
  have a := (rest_actual_flat_time0_and_mixed i).1
  have b := (rest_actual_flat_time0_and_mixed i).2
  change -(C.metric (restTimeWrittenSlice τ x) 0 i.succ)/(-(C.metric (restTimeWrittenSlice τ x) 0 0))=
    -(C.metric (restTimeWrittenSlice τ x) 0 i.succ-originalRestFlatMetric 0 i.succ)/
      (1-(C.metric (restTimeWrittenSlice τ x) 0 0-originalRestFlatMetric 0 0))
  rw [a,b,sub_zero]
  congr 1
  ring

theorem rest_actual_same_orbitCut_theta_true_derivative
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (τ : ℝ)
    (x : SpaceModel) (hx : restTimeWrittenSlice τ x∈V) (i d : Ix3) :
    let a := C.state τ (.inl (0,0))
    let p := C.state τ (.inl (0,i.succ))
    let D := graphDir (endUnitAxis d)
    D (fun y=>restActualPhysicalOrbitShift C.metric (restTimeWrittenSlice τ y) i) x=
      -(D p x)/(1-a x)-p x*(D a x)/(1-a x)^2 := by
  let a := C.state τ (.inl (0,0))
  let p := C.state τ (.inl (0,i.succ))
  let f := fun y=>1-a y
  let U := (restTimeWrittenSlice τ) ⁻¹' V
  have O := C.isOpen.preimage (rest_true_time_slice_continuous τ)
  have S (k : RestPhysicalComponent) : DifferentiableAt ℝ (C.state τ k) x :=
    (((rest_original_stationary_state_smooth C τ k U (fun _ h=>h)) x hx).contDiffAt
      (O.mem_nhds hx)).differentiableAt (by simp)
  have fa : f x= -(C.metric (restTimeWrittenSlice τ x) 0 0) := by
    change 1-(C.metric (restTimeWrittenSlice τ x) 0 0-originalRestFlatMetric 0 0)=_
    rw [(rest_actual_flat_time0_and_mixed i).1]
    ring
  have f0 : f x≠0 := by rw [fa]; exact neg_ne_zero.mpr (C.timelike _ hx).ne
  let D := graphDir (endUnitAxis d)
  have hd := (hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).sub ((S (.inl (0,0))).hasFDerivAt)
  change HasFDerivAt f _ x at hd
  have df : DifferentiableAt ℝ f x := hd.differentiableAt
  have dp : DifferentiableAt ℝ p x := S _
  have slopeF : D f x= -D a x := by
    unfold D graphDir
    rw [hd.fderiv,zero_sub,neg_apply]
  let ℓ := normCutLine x (endUnitAxis d)
  have t0 : ℓ 0=x := by simp [ℓ,normCutLine]
  have FL : HasDerivAt (fun t=>f (ℓ t)) (D f x) 0 := norm_cut_line_derivative f (A:=endUnitAxis d) df
  have PL : HasDerivAt (fun t=>p (ℓ t)) (D p x) 0 := norm_cut_line_derivative p (A:=endUnitAxis d) dp
  have hD : DifferentiableAt ℝ (fun y=>-(p y)/f y) x := by
    simp only [div_eq_mul_inv]
    exact dp.neg.mul ((differentiableAt_inv f0).comp x df)
  have N := norm_cut_line_derivative (fun y=>-(p y)/f y) (A:=endUnitAxis d) hD
  have F0 : f (ℓ 0)≠0 := by rw [t0]; exact f0
  have Q := PL.neg.div FL F0
  have E := N.unique Q
  change D (fun y=>-(p y)/f y) x=((-(D p x))*f (ℓ 0)-(-(p (ℓ 0)))*D f x)/(f (ℓ 0))^2 at E
  rw [t0,slopeF] at E
  have P : (fun y=>restActualPhysicalOrbitShift C.metric (restTimeWrittenSlice τ y) i)=
      (fun y=>-(p y)/f y) := funext (fun y=>rest_actual_same_orbitCut_theta_reads_mixed_slot C τ y i)
  change D (fun y=>restActualPhysicalOrbitShift C.metric (restTimeWrittenSlice τ y) i) x=_
  rw [P,E]
  change _= -(D p x)/(f x)-p x*(D a x)/(f x)^2
  field_simp [f0]

theorem rest_actual_same_physical_orbit_theta_log_first_jet
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V) :
    ∃ R,∃ K≥0,∀ x : SpaceModel,R<‖x‖ → ∀ i : Ix3,
      |restActualPhysicalOrbitShift C.metric (restTimeWrittenSlice τ x) i|≤
        K*((1+Real.log ‖x‖)/‖x‖^2) ∧
      ∀ d : Ix3,|graphDir (endUnitAxis d)
        (fun y=>restActualPhysicalOrbitShift C.metric (restTimeWrittenSlice τ y) i) x|≤
          K*((1+Real.log ‖x‖)/‖x‖^3) := by
  obtain ⟨A,A0,P⟩ := rest_actual_critical_native_state_has_common_pure_C1 L
  obtain ⟨B,B0,W⟩ := rest_actual_true_critical_log_zeroth_first_uniform L
  obtain ⟨time,_⟩ := rest_actual_harmonic_critical_coefficient_is_isotropic L tail
  let R := max (max S (max (2*L.radius) 2)) (2*A)
  let K := 2*B+4*B*A
  have K0 : 0≤K := by unfold K; positivity
  refine ⟨R,K,K0,?_⟩
  intro x hx i
  let r := ‖x‖
  let z := restTimeWrittenSlice τ x
  let a := C.state τ (.inl (0,0))
  let p := C.state τ (.inl (0,i.succ))
  let f := 1-a x
  let l := 1+Real.log r
  have atR : max (2*L.radius) 2<r := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hx
  have zr : z∈V := tail x (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hx)
  have r2 : 2≤r := (le_max_right _ _).trans atR.le
  have r0 : 0<r := by linarith only [r2]
  have l0 : 0≤l := by
    have H := Real.log_nonneg (by linarith only [r2] : (1:ℝ)≤r)
    unfold l
    linarith
  have P' := P x ((max_le_max le_rfl (by norm_num : (1:ℝ)≤2)).trans_lt atR)
  have W' := W x atR
  have a2 : a x≤1/2 := by
    refine (le_abs_self _).trans ((P' (.inl (0,0))).1.trans ?_)
    exact (div_le_iff₀ r0).2 (by linarith only [(le_max_right (max S (max (2*L.radius) 2)) (2*A)).trans hx.le])
  have f2 : 1/2≤f := by unfold f; linarith only [a2]
  have f0 : 0<f := (by norm_num : (0:ℝ)<1/2).trans_le f2
  have inv : f⁻¹≤2 := by
    rw [inv_eq_one_div,div_le_iff₀ f0]
    linarith only [f2]
  have invsq : (f^2)⁻¹≤4 := by
    rw [←inv_pow]
    exact (pow_le_pow_left₀ (inv_nonneg.mpr f0.le) inv 2).trans_eq (by norm_num)
  have b0 : L.coefficient (.inl (0,i.succ))=0 := (time i).1
  have Bp : |p x|≤B*(l/r^2) := by
    have H := (W' (.inl (0,i.succ))).1
    change |p x-L.coefficient (.inl (0,i.succ))*r⁻¹|≤_ at H
    rwa [b0,zero_mul,sub_zero] at H
  have Kb : 2*B≤K := by unfold K; nlinarith only [mul_nonneg B0 A0]
  refine ⟨?_,?_⟩
  · rw [rest_actual_same_orbitCut_theta_reads_mixed_slot C τ x i]
    change |-(p x)/f|≤K*(l/r^2)
    rw [abs_div,abs_neg,abs_of_pos f0,div_eq_mul_inv]
    have D := mul_le_mul Bp inv (inv_nonneg.mpr f0.le) (mul_nonneg B0 (div_nonneg l0 (sq_nonneg r)))
    exact (D.trans_eq (show _=2*B*(l/r^2) by ring)).trans
      (mul_le_mul_of_nonneg_right Kb (div_nonneg l0 (sq_nonneg r)))
  · intro d
    let D := graphDir (endUnitAxis d)
    have p' : |D p x|≤B*(l/r^3) := by
      have H := (W' (.inl (0,i.succ))).2 d
      change |D p x+L.coefficient (.inl (0,i.succ))*r^(-3:ℝ)*x d|≤_ at H
      rwa [b0,zero_mul,zero_mul,add_zero] at H
    have a' : |D a x|≤A/r^2 := (P' (.inl (0,0))).2 d
    rw [rest_actual_same_orbitCut_theta_true_derivative C τ x zr i d]
    change |-(D p x)/f-p x*(D a x)/f^2|≤K*(l/r^3)
    have E : |-(D p x)/f-p x*(D a x)/f^2|≤|D p x| * f⁻¹+(|p x| * |D a x|)*(f^2)⁻¹ := by
      have H := abs_add_le (-(D p x)/f) (-(p x*(D a x)/f^2))
      simpa only [sub_eq_add_neg,abs_neg,abs_div,abs_mul,abs_of_pos f0,abs_of_nonneg (sq_nonneg f),
        div_eq_mul_inv,abs_of_nonneg (inv_nonneg.mpr f0.le),
        abs_of_nonneg (inv_nonneg.mpr (sq_nonneg f))] using H
    have Q₁ := mul_le_mul p' inv (inv_nonneg.mpr f0.le) (mul_nonneg B0 (div_nonneg l0 (pow_nonneg r0.le _)))
    have Q₂ := mul_le_mul (mul_le_mul Bp a' (abs_nonneg _) (mul_nonneg B0 (div_nonneg l0 (sq_nonneg r))))
      invsq (inv_nonneg.mpr (sq_nonneg f)) (mul_nonneg
        (mul_nonneg B0 (div_nonneg l0 (sq_nonneg r))) (div_nonneg A0 (sq_nonneg r)))
    have comp : l/r^4≤l/r^3 := by
      apply div_le_div_of_nonneg_left l0 (pow_pos r0 _)
      exact pow_le_pow_right₀ (by linarith only [r2] : 1≤r) (by norm_num)
    have Q₂' := Q₂.trans_eq (show _=4*B*A*(l/r^4) by ring)
    calc
      _≤(B*(l/r^3))*2+4*B*A*(l/r^4) := E.trans (add_le_add Q₁ Q₂')
      _≤_ := by
        have J := mul_le_mul_of_nonneg_left comp (by positivity : 0≤4*B*A)
        unfold K
        linarith only [J]

#print axioms rest_actual_same_orbitCut_theta_reads_mixed_slot
#print axioms rest_actual_same_orbitCut_theta_true_derivative
#print axioms rest_actual_same_physical_orbit_theta_log_first_jet
end
end EMClassification.Tod3.RestHarmonic
