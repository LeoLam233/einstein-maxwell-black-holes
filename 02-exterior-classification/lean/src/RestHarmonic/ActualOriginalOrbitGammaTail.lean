import integration_tod3.RestActualQuantitativePhysicalLog
import integration_tod3.RestActualOriginalCriticalMass
import integration_tod3.RestActualTwistCriticalAssembly

/-! Original C30R (outer-leading). The exact opposite mass
monopoles in f and the spatial metric cancel in the true
stationary orbit metric γ=f g_sp+g₀⊗g₀. Neither γ nor θ
is chosen independently of the same original harmonic chart. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Tod4 SpinClifford RestNewton
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def restActualPhysicalOrbitMetric (g : Cov2) (z : SpaceTimeModel) : Matrix Ix3 Ix3 ℝ :=
  Matrix.of (fun i j=> (-(g z 0 0))*g z i.succ j.succ+g z 0 i.succ*g z 0 j.succ)

def restActualPhysicalOrbitShift (g : Cov2) (z : SpaceTimeModel) (i : Ix3) : ℝ :=
  -(g z 0 i.succ)/(-(g z 0 0))

def restActualOrbitDelta (i j : Ix3) : ℝ := if i=j then 1 else 0

theorem rest_actual_flat_time0_and_mixed (i : Ix3) :
    originalRestFlatMetric 0 0= -1 ∧ originalRestFlatMetric 0 i.succ=0 := by
  constructor
  · rfl
  · unfold originalRestFlatMetric
    exact Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i).symm

theorem rest_actual_same_orbitCut_exact_gamma_cancellation
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (τ : ℝ)
    (x : SpaceModel) (i j : Ix3) :
    let w := C.state τ
    let a := w (.inl (0,0)) x
    let h := w (.inl (i.succ,j.succ)) x
    let p := w (.inl (0,i.succ)) x
    let q := w (.inl (0,j.succ)) x
    restActualPhysicalOrbitMetric C.metric (restTimeWrittenSlice τ x) i j-restActualOrbitDelta i j=
      (h-a*restActualOrbitDelta i j)-a*h+p*q := by
  let g := C.metric
  let z := restTimeWrittenSlice τ x
  change (-g z 0 0)*g z i.succ j.succ+g z 0 i.succ*g z 0 j.succ-restActualOrbitDelta i j=
    ((g z i.succ j.succ-originalRestFlatMetric i.succ j.succ)-
      (g z 0 0-originalRestFlatMetric 0 0)*restActualOrbitDelta i j)-
      (g z 0 0-originalRestFlatMetric 0 0)*(g z i.succ j.succ-originalRestFlatMetric i.succ j.succ)+
      (g z 0 i.succ-originalRestFlatMetric 0 i.succ)*(g z 0 j.succ-originalRestFlatMetric 0 j.succ)
  rw [rest_actual_flat_time0_and_mixed i |>.1,rest_actual_flat_time0_and_mixed i |>.2,
    rest_actual_flat_time0_and_mixed j |>.2,rest_original_flat_spatial_slot]
  unfold restActualOrbitDelta
  ring

theorem rest_actual_same_orbitCut_exact_gamma_first_derivative
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V) (τ : ℝ)
    (x : SpaceModel) (hx : restTimeWrittenSlice τ x∈V) (i j d : Ix3) :
    let w := C.state τ
    let a := w (.inl (0,0))
    let h := w (.inl (i.succ,j.succ))
    let p := w (.inl (0,i.succ))
    let q := w (.inl (0,j.succ))
    let D := graphDir (endUnitAxis d)
    D (fun y=>restActualPhysicalOrbitMetric C.metric (restTimeWrittenSlice τ y) i j) x=
      (D h x-D a x*restActualOrbitDelta i j)-(D a x*h x+a x*D h x)+(D p x*q x+p x*D q x) := by
  let a := C.state τ (.inl (0,0))
  let h := C.state τ (.inl (i.succ,j.succ))
  let p := C.state τ (.inl (0,i.succ))
  let q := C.state τ (.inl (0,j.succ))
  let Δ := restActualOrbitDelta i j
  let D := graphDir (endUnitAxis d)
  have e : (fun y=>restActualPhysicalOrbitMetric C.metric (restTimeWrittenSlice τ y) i j)=
      (fun y=>(h y-a y*Δ)-a y*h y+p y*q y+Δ) := by
    funext y
    exact (sub_eq_iff_eq_add.mp (rest_actual_same_orbitCut_exact_gamma_cancellation C τ y i j))
  let U := (restTimeWrittenSlice τ) ⁻¹' V
  have O := C.isOpen.preimage (rest_true_time_slice_continuous τ)
  have S (k : RestPhysicalComponent) : DifferentiableAt ℝ (C.state τ k) x :=
    (((rest_original_stationary_state_smooth C τ k U (fun _ h=>h)) x hx).contDiffAt
      (O.mem_nhds hx)).differentiableAt (by simp)
  let da := (S (.inl (0,0))).hasFDerivAt
  let dh := (S (.inl (i.succ,j.succ))).hasFDerivAt
  let dp := (S (.inl (0,i.succ))).hasFDerivAt
  let dq := (S (.inl (0,j.succ))).hasFDerivAt
  have f := (((dh.sub (da.mul_const Δ)).sub (da.mul dh)).add (dp.mul dq)).add_const Δ
  change D (fun y=>restActualPhysicalOrbitMetric C.metric (restTimeWrittenSlice τ y) i j) x=_
  rw [e]
  unfold D graphDir
  have E := f.fderiv
  change fderiv ℝ (fun y=>(h y-a y*Δ)-a y*h y+p y*q y+Δ) x=_ at E
  rw [E]
  simp only [add_apply,sub_apply,smul_apply,smul_eq_mul]
  change _=(fderiv ℝ h x (endUnitAxis d)-fderiv ℝ a x (endUnitAxis d)*Δ)-
    (fderiv ℝ a x (endUnitAxis d)*h x+a x*fderiv ℝ h x (endUnitAxis d))+
      (fderiv ℝ p x (endUnitAxis d)*q x+p x*fderiv ℝ q x (endUnitAxis d))
  ring

private theorem rest_actual_abs_sub_two (a b : ℝ) : |a-b|≤|a|+|b| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)

theorem rest_actual_same_physical_orbit_gamma_log_first_jet
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V) :
    ∃ R,∃ K≥0,∀ x : SpaceModel,R<‖x‖ → ∀ i j : Ix3,
      |restActualPhysicalOrbitMetric C.metric (restTimeWrittenSlice τ x) i j-restActualOrbitDelta i j|≤
        K*((1+Real.log ‖x‖)/‖x‖^2) ∧
      ∀ d : Ix3,|graphDir (endUnitAxis d)
        (fun y=>restActualPhysicalOrbitMetric C.metric (restTimeWrittenSlice τ y) i j) x|≤
          K*((1+Real.log ‖x‖)/‖x‖^3) := by
  obtain ⟨A,A0,P⟩ := rest_actual_critical_native_state_has_common_pure_C1 L
  obtain ⟨B,B0,W⟩ := rest_actual_true_critical_log_zeroth_first_uniform L
  obtain ⟨_,space⟩ := rest_actual_harmonic_critical_coefficient_is_isotropic L tail
  let R := max S (max (2*L.radius) 2)
  let K := 2*B+4*A^2
  have K0 : 0≤K := by unfold K; positivity
  refine ⟨R,K,K0,?_⟩
  intro x hx i j
  let r := ‖x‖
  let z := restTimeWrittenSlice τ x
  let δ := restActualOrbitDelta i j
  let a := C.state τ (.inl (0,0))
  let h := C.state τ (.inl (i.succ,j.succ))
  let p := C.state τ (.inl (0,i.succ))
  let q := C.state τ (.inl (0,j.succ))
  let M := L.coefficient (.inl (0,0))
  let l := 1+Real.log r
  have atR := (le_max_right _ _).trans_lt hx
  have zr : z∈V := tail x ((le_max_left _ _).trans_lt hx)
  have r2 : 2≤r := (le_max_right (2*L.radius) 2).trans atR.le
  have r0 : 0<r := by linarith only [r2]
  have l1 : 1≤l := by
    have H := Real.log_nonneg (by linarith only [r2] : (1:ℝ)≤r)
    unfold l
    linarith
  have l0 : 0≤l := zero_le_one.trans l1
  have P' := P x ((max_le_max le_rfl (by norm_num : (1:ℝ)≤2)).trans_lt atR)
  have W' := W x atR
  have Mij : L.coefficient (.inl (i.succ,j.succ))=M*δ := by
    have E := space i j
    change L.coefficient (.inl (i.succ,j.succ))=if i=j then M else 0 at E
    rw [E]
    by_cases e : i=j <;> simp [δ,restActualOrbitDelta,e,M]
  have d1 : |δ|≤1 := by by_cases e : i=j <;> simp [δ,restActualOrbitDelta,e]
  have Ea : |a x-M*r⁻¹|≤B*(l/r^2) := (W' (.inl (0,0))).1
  have Eh : |h x-M*δ*r⁻¹|≤B*(l/r^2) := by
    have a := (W' (.inl (i.succ,j.succ))).1
    change |h x-L.coefficient (.inl (i.succ,j.succ))*r⁻¹|≤B*(l/r^2) at a
    rwa [Mij] at a
  have Hb : |h x-a x*δ|≤2*B*(l/r^2) := by
    rw [show h x-a x*δ=(h x-M*δ*r⁻¹)-(a x-M*r⁻¹)*δ by ring]
    refine (rest_actual_abs_sub_two _ _).trans ?_
    rw [abs_mul]
    have Q := mul_le_mul Ea d1 (abs_nonneg _) (mul_nonneg B0 (div_nonneg l0 (sq_nonneg r)))
    exact (add_le_add Eh Q).trans_eq (by ring)
  have price (k : RestPhysicalComponent) : |C.state τ k x|≤A/r := (P' k).1
  have absProductZero (k j : RestPhysicalComponent) :
      |C.state τ k x*C.state τ j x|≤A^2/r^2 := by
    rw [abs_mul]
    exact (mul_le_mul (price k) (price j) (abs_nonneg _) (div_nonneg A0 r0.le)).trans_eq (by ring)
  have bound (n : ℕ) : 2*B*(l/r^n)+4*(A^2/r^n)≤K*(l/r^n) := by
    have J := mul_le_mul_of_nonneg_left l1 (by positivity : 0≤4*A^2)
    unfold K
    have H := div_le_div_of_nonneg_right J (pow_nonneg r0.le n)
    linarith only [H,show (4*A^2*1)/r^n=4*(A^2/r^n) by ring,
      show (4*A^2*l)/r^n=4*A^2*(l/r^n) by ring]
  refine ⟨?_,?_⟩
  · rw [rest_actual_same_orbitCut_exact_gamma_cancellation C τ x i j]
    change |(h x-a x*δ)-a x*h x+p x*q x|≤_
    have H := (rest_actual_abs_sub_two (h x-a x*δ) (a x*h x)).trans (add_le_add Hb (absProductZero _ _))
    exact (((abs_add_le ..).trans (add_le_add H (absProductZero _ _))).trans
      (by nlinarith only [div_nonneg (sq_nonneg A) (sq_nonneg r)])).trans (bound 2)
  · intro d
    let D := graphDir (endUnitAxis d)
    have Qa : |D a x+M*r^(-3:ℝ)*x d|≤B*(l/r^3) := (W' (.inl (0,0))).2 d
    have Qh : |D h x+M*δ*r^(-3:ℝ)*x d|≤B*(l/r^3) := by
      have p := (W' (.inl (i.succ,j.succ))).2 d
      change |D h x+L.coefficient (.inl (i.succ,j.succ))*r^(-3:ℝ)*x d|≤B*(l/r^3) at p
      rwa [Mij] at p
    have Hq : |D h x-D a x*δ|≤2*B*(l/r^3) := by
      rw [show D h x-D a x*δ=(D h x+M*δ*r^(-3:ℝ)*x d)-(D a x+M*r^(-3:ℝ)*x d)*δ by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have Q := mul_le_mul Qa d1 (abs_nonneg _) (mul_nonneg B0 (div_nonneg l0 (pow_nonneg r0.le _)))
      exact (add_le_add Qh Q).trans_eq (by ring)
    have Dp (k j : RestPhysicalComponent) :
        |D (C.state τ k) x*C.state τ j x|≤A^2/r^3 := by
      rw [abs_mul]
      exact (mul_le_mul ((P' k).2 d) (price j) (abs_nonneg _) (div_nonneg A0 (sq_nonneg r))).trans_eq (by ring)
    have Dq (k j : RestPhysicalComponent) :
        |C.state τ j x*D (C.state τ k) x|≤A^2/r^3 := by rw [mul_comm]; exact Dp k j
    rw [rest_actual_same_orbitCut_exact_gamma_first_derivative C τ x zr i j d]
    change |(D h x-D a x*δ)-(D a x*h x+a x*D h x)+(D p x*q x+p x*D q x)|≤_
    have F := (abs_add_le (D a x*h x) (a x*D h x)).trans
      (add_le_add (Dp (.inl (0,0)) _) (Dq (.inl (i.succ,j.succ)) _))
    have G := (abs_add_le (D p x*q x) (p x*D q x)).trans
      (add_le_add (Dp (.inl (0,i.succ)) _) (Dq (.inl (0,j.succ)) _))
    have J := (abs_add_le ..).trans (add_le_add ((rest_actual_abs_sub_two _ _).trans (add_le_add Hq F)) G)
    exact (J.trans_eq (show _=2*B*(l/r^3)+4*(A^2/r^3) by ring)).trans (bound 3)

#print axioms rest_actual_same_orbitCut_exact_gamma_cancellation
#print axioms rest_actual_same_orbitCut_exact_gamma_first_derivative
#print axioms rest_actual_same_physical_orbit_gamma_log_first_jet
end
end EMClassification.Tod3.RestHarmonic
