import TOD2_REALIZATION_MP_TRUE_NATIVE_RICCI_EINSTEIN_R14
import TOD2_REALIZATION_MP_NATIVE_MAXWELL_DUAL_ALGEBRA_R4
import TOD2_REALIZATION_MP_NATIVE_TIME_POTENTIAL_CLOSED_R6

/-! Both Maxwell equations and the Einstein equation on
the exact native MP exterior, using the same original
metric and Faraday field at each point. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4890
set_option maxHeartbeats 4770000
local notation "V" => SpaceTimeModel
namespace MPCenters
variable {k:ℕ}

def actualMPFullNativePotentialScalar (P:MPCenters k) : V→ℝ := fun z=>(P.actualMPFullNativeH z)⁻¹

theorem actualMP_potential_and_native_original_F_read
    (P:MPCenters k) (z:V) (x:P.Exterior) (Z:normMPNativeSpatialProjection z=x.val) :
    ContDiffAt ℝ 2 P.actualMPFullNativePotentialScalar z ∧
      P.actualMPFullNativeFaraday z=mpNativeTimePotentialCurvature P.actualMPFullNativePotentialScalar z := by
  let H := P.actualMPFullNativeH
  let U := P.actualMPFullNativeLogGradient
  have hp : 0<H z := P.actualMPAmbientH_pos _
  have Hreg : ContDiffAt ℝ 2 H z := by
    have c : ContDiffAt ℝ 2 P.actualMPAmbientH x.val :=
      (P.actualMP_native_exterior_smooth_field_and_axis_gradient x).1.of_le (by simp)
    exact (show ContDiffAt ℝ 2 P.actualMPAmbientH (normMPNativeSpatialProjection z) from Z.symm ▸ c).comp z
      normMPNativeSpatialProjection.contDiff.contDiffAt
  have dH := Hreg.differentiableAt (by decide)
  have hrow (i:Ix4) : fderiv ℝ H z (eAxis i)=H z*Fin.cases (0:ℝ) (U z) i := by
    have r := (P.actualMP_native_all_cartesian_scalar_and_log_words z x Z i 0).1
    change (fderiv ℝ H z) (eAxis i)=_ at r
    rw [r]
    refine Fin.cases ?_ (fun j=>?_) i
    · simp
    · have p : H z=P.actualMPAmbientH x.val := by
        change P.actualMPAmbientH (normMPNativeSpatialProjection z)=_
        rw [Z]
      change P.actualMPAmbientAxisGradient x.val j=
        H z*(P.actualMPAmbientAxisGradient (normMPNativeSpatialProjection z) j/
          P.actualMPAmbientH (normMPNativeSpatialProjection z))
      rw [Z,p]
      field_simp [(P.actualMPAmbientH_pos x.val).ne']
  have dPot (i:Ix4) : chartPartial P.actualMPFullNativePotentialScalar z i=
      Fin.cases 0 (fun j:Ix3=> -(H z)⁻¹*U z j) i := by
    have f := congrArg (fun A:V→L[ℝ]ℝ=>A (eAxis i))
      ((hasDerivAt_inv hp.ne').hasFDerivAt.comp z dH.hasFDerivAt).fderiv
    change chartPartial P.actualMPFullNativePotentialScalar z i=_ at f
    rw [f]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,hrow,smul_eq_mul]
    refine Fin.cases ?_ (fun j=>?_) i
    · simp
    · simp only [Fin.cases_succ]
      field_simp [hp.ne']
  refine ⟨Hreg.inv hp.ne',?_⟩
  ext i j
  unfold actualMPFullNativeFaraday mpNativeTimePotentialCurvature
  rw [dPot,dPot]
  refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j <;>
    simp [mpStaticLogElectricFaraday,H,U]

theorem actualMP_native_dF_zero
    (P:MPCenters k) (z:V) (x:P.Exterior) (Z:normMPNativeSpatialProjection z=x.val)
    (i j l:Ix4) :
    exteriorDerivative P.actualMPFullNativeFaraday z i j l=0 := by
  have O : IsOpen ((normMPNativeSpatialProjection : V→Spatial) ⁻¹' (Set.range P.center)ᶜ) :=
    (Set.finite_range P.center).isClosed.isOpen_compl.preimage normMPNativeSpatialProjection.continuous
  have hz : z∈(normMPNativeSpatialProjection : V→Spatial) ⁻¹' (Set.range P.center)ᶜ := by
    change normMPNativeSpatialProjection z∉Set.range P.center
    rw [Z]
    rintro ⟨a,h⟩
    exact x.property a h.symm
  have near (a b:Ix4) : (fun y=>P.actualMPFullNativeFaraday y a b)=ᶠ[𝓝 z]
      (fun y=>mpNativeTimePotentialCurvature P.actualMPFullNativePotentialScalar y a b) := by
    filter_upwards [O.mem_nhds hz] with y hy
    have N : ∀i:Fin k,normMPNativeSpatialProjection y≠P.center i :=
      fun m h=>hy ⟨m,h.symm⟩
    exact congrArg (fun G:FourMatrix=>G a b)
      (P.actualMP_potential_and_native_original_F_read y ⟨normMPNativeSpatialProjection y,N⟩ rfl).2
  exact norm_MP_time_potential_exteriorDeriv_zero_on_same_germ _ _ z
    (P.actualMP_potential_and_native_original_F_read z x Z).1 near i j l

theorem actualMP_native_dStarF_zero
    (P:MPCenters k) (z:V) (x:P.Exterior) (Z:normMPNativeSpatialProjection z=x.val)
    (i j l:Ix4) :
    exteriorDerivative (hodgeTwo P.actualMPFullNativeMetric P.actualMPFullNativeFaraday) z i j l=0 := by
  let H := P.actualMPFullNativeH
  let U := P.actualMPFullNativeLogGradient
  let W := P.actualMPAmbientLogHessian x.val
  let S := fun y:V=>P.actualMPAmbientAxisGradient (normMPNativeSpatialProjection y)
  have rH : DifferentiableAt ℝ H z :=
    (show DifferentiableAt ℝ P.actualMPAmbientH (normMPNativeSpatialProjection z) from
      Z.symm ▸ (P.actualMP_native_exterior_smooth_field_and_axis_gradient x).1.differentiableAt (by simp)).comp z
        normMPNativeSpatialProjection.differentiableAt
  have rU (i:Ix3) : DifferentiableAt ℝ (fun y=>U y i) z :=
    (show DifferentiableAt ℝ (fun y=>P.actualMPAmbientLogGradient y i) (normMPNativeSpatialProjection z) from
      Z.symm ▸ ((P.actualMP_native_exterior_log_first_grad_smooth x).2 i).differentiableAt (by simp)).comp z
        normMPNativeSpatialProjection.differentiableAt
  have hs (y:V) (i:Ix3) : S y i=H y*U y i := by
    unfold S H U actualMPFullNativeH actualMPFullNativeLogGradient actualMPAmbientLogGradient
    change P.actualMPAmbientAxisGradient (normMPNativeSpatialProjection y) i=
      P.actualMPAmbientH _*(P.actualMPAmbientAxisGradient _ i/P.actualMPAmbientH _)
    field_simp [(P.actualMPAmbientH_pos (normMPNativeSpatialProjection y)).ne']
  have rs (i:Ix3) : DifferentiableAt ℝ (fun y=>S y i) z := by simp_rw [hs];exact rH.mul (rU i)
  let D := fun (s:Ix4) (i:Ix3)=>chartPartial (fun y=>S y i) z s
  have gU : U z=P.actualMPAmbientLogGradient x.val := by change P.actualMPAmbientLogGradient (normMPNativeSpatialProjection z)=_;rw [Z]
  have du (s:Ix4) (i:Ix3) : D s i=
      Fin.cases 0 (fun j:Ix3=>H z*(W j i+U z j*U z i)) s := by
    unfold D
    simp_rw [hs]
    have q := congrArg (fun f:V→L[ℝ]ℝ=>f (eAxis s)) (fderiv_fun_mul rH (rU i))
    change chartPartial (fun y=>H y*U y i) z s = _ at q
    rw [q]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
    have d₁ := (P.actualMP_native_all_cartesian_scalar_and_log_words z x Z s s).1
    have d₂ := (P.actualMP_native_all_cartesian_scalar_and_log_words z x Z s s).2.2 i
    change fderiv ℝ H z (eAxis s)=_ at d₁
    change fderiv ℝ (fun y=>U y i) z (eAxis s)=_ at d₂
    rw [d₁,d₂]
    refine Fin.cases ?_ (fun j=>?_) s
    · simp
    · simp only [Fin.cases_succ]
      have e : S z j=P.actualMPAmbientAxisGradient x.val j := by change P.actualMPAmbientAxisGradient (normMPNativeSpatialProjection z) j=_;rw [Z]
      rw [←e,hs]
      ring
  have stat : ∀i:Ix3,D 0 i=0 := fun i=>du 0 i
  have harmonic : (∑k:Ix3,D k.succ k)=0 := by
    have h := (P.actualMP_true_log_first_second_and_harmonic x).2.2.2
    simp_rw [du,Fin.cases_succ]
    rw [←Finset.mul_sum,Finset.sum_add_distrib,gU]
    simp_rw [←pow_two]
    change H z*((∑k:Ix3,W k k)+(∑k:Ix3,(P.actualMPAmbientLogGradient x.val k)^2))=0
    rw [h,mul_zero]
  have g (y:V) : P.actualMPFullNativeMetric y=mpStaticNativeMetric (H y) := rfl
  have f (y:V) : P.actualMPFullNativeFaraday y=mpStaticNativeFaraday (H y) (S y) := by
    rw [norm_MP_static_actual_log_electric_matches_Native]
    unfold actualMPFullNativeFaraday
    congr 1
  have star (y:V) : hodgeTwo P.actualMPFullNativeMetric P.actualMPFullNativeFaraday y=mpStaticFluxNativeDual (S y) :=
    norm_MP_native_hodge_exact_flux_from_same_metric _ _ y (H y) (P.actualMPAmbientH_pos _).ne' _ (g y) (f y)
  have d (a b c:Ix4) :
      chartPartial (fun y=>hodgeTwo P.actualMPFullNativeMetric P.actualMPFullNativeFaraday y b c) z a=
        mpStaticFluxNativeDual (D a) b c := by
    simp_rw [star]
    let G := fun k:Ix3=>fun y:V=>leviCivita b c 0 k.succ*S y k
    have v := HasFDerivAt.fun_sum (u:=Finset.univ)
      (fun k (_:k∈Finset.univ)=>((rs k).hasFDerivAt.const_mul (leviCivita b c 0 k.succ)))
    have v₀ := v.neg
    have q := congrArg (fun L:V→L[ℝ]ℝ=>L (eAxis a)) v₀.fderiv
    change chartPartial (fun y=> -(∑k:Ix3,G k y)) z a=_ at q
    unfold mpStaticFluxNativeDual
    rw [q]
    simp only [_root_.neg_apply,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,D,chartPartial]
  unfold exteriorDerivative
  rw [d,d,d,norm_MP_native_flux_cyclic_harmonic D stat harmonic]

theorem actualMP_EinsteinMaxwellAt_on_true_exterior
    (P:MPCenters k) (z:V) (x:P.Exterior) (Z:normMPNativeSpatialProjection z=x.val) :
    EinsteinMaxwellAt P.actualMPFullNativeMetric P.actualMPFullNativeFaraday z :=
  ⟨P.actualMP_true_native_Einstein_original_equation z x Z,P.actualMP_native_dF_zero z x Z,
    P.actualMP_native_dStarF_zero z x Z⟩

end MPCenters
end
end EMClassification
#print axioms EMClassification.MPCenters.actualMP_potential_and_native_original_F_read
#print axioms EMClassification.MPCenters.actualMP_native_dF_zero
#print axioms EMClassification.MPCenters.actualMP_native_dStarF_zero
#print axioms EMClassification.MPCenters.actualMP_EinsteinMaxwellAt_on_true_exterior
