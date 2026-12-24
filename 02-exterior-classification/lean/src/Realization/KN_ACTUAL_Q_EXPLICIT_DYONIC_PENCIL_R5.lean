import TOD2_REALIZATION_KN_ACTUAL_SIGNED_QCHART_DYONIC_ELECTROVAC_R3
import TOD2_REALIZATION_KN_ACTUAL_DYONIC_PENCIL_NATIVE_POLAR_READ_R5

/-! The written positive q coordinate of the electrovac proof and
the all-poles native dyonic pencil share the exact ζ and ξ coefficients
with q=-cos θ. This relation retains charge zero and both charge signs. -/
namespace EMClassification.KNConverse
open Set EMClassification.Tod3.StationaryTransform EMClassification.Tod3.ChartCovariance
noncomputable section
set_option autoImplicit false

def knActualQOne (i j:Ix4) : ℝ := if i=j then 1 else 0

def knActualQEta (a q:ℝ) (i:Ix4) : ℝ :=
  knActualQOne 0 i-a*(1-q^2)*knActualQOne 3 i

def knActualQXi (r a:ℝ) (i:Ix4) : ℝ :=
  (r^2+a^2)*knActualQOne 3 i-a*knActualQOne 0 i

def knActualQWedge (u v:Ix4→ℝ) (i j:Ix4) : ℝ :=
  u i*v j-u j*v i

def knActualExplicitQFaraday (a Qe Qm:ℝ) : Cov2 :=
  fun x i j=>
    let r:=axisRead 1 x
    let q:=axisRead 2 x
    let S:=knNativeSigma a r (-q)
    let ζ:=knActualQWedge (knActualQOne 1) (knActualQEta a q) i j
    let ξ:=knActualQWedge (knActualQOne 2) (knActualQXi r a) i j
    let D:=r^2-a^2*q^2
    let E:=2*a*r*(-q)
    Qe*((D*ζ+E*ξ)/S^2)+Qm*((-E*ζ+D*ξ)/S^2)

theorem kn_actual_Q_explicit_dyonic_agrees_with_same_BL_physical_pencil
    (P:Parameters) (Qe Qm:ℝ) (Q:P.charge=physicalTotalKNCharge Qe Qm)
    (x:SpaceTimeModel) (r0:0<axisRead 1 x) :
    knDyonicOriginalWrittenFaraday P Qe Qm x=knActualExplicitQFaraday P.spin Qe Qm x := by
  let r:=axisRead 1 x
  let q:=axisRead 2 x
  let a:=P.spin
  let D:=knNormalizedDensity r a (-q)
  let U:=knWrittenComplexU a x
  let Z:=actualKNWrittenPencil a x
  have ⟨re₀,im₀,_,_⟩:=kn_offshell_original_inverse_and_density r a (-q) r0
  have Re : (knNormalizedComplexInv r a (-q)).re=r*D:=re₀
  have Im : (knNormalizedComplexInv r a (-q)).im= -a*(-q)*D:=im₀
  have Ue:U=knNormalizedComplexInv r a (-q):=kn_actual_written_positive_oriented_U_read a x
  rw [←Ue] at Re Im
  have I (k:Ix4) : knCot k=fun i=>(knActualQOne k i:ℂ) := by
    funext i
    by_cases e:k=i <;> simp [knCot,knActualQOne,e,eq_comm]
  have E (i:Ix4) : knEta a (-q) i=(knActualQEta a q i:ℂ) := by
    unfold knEta knActualQEta
    rw [I,I,neg_sq]
    push_cast
    rfl
  have H (i:Ix4) : knXi r a i=(knActualQXi r a i:ℂ) := by
    unfold knXi knActualQXi
    rw [I,I]
    push_cast
    rfl
  have U₂ (i j:Ix4) : Z i j=U^2*
      ((knActualQWedge (knActualQOne 1) (knActualQEta a q) i j:ℂ)+
        Complex.I*(knActualQWedge (knActualQOne 2) (knActualQXi r a) i j:ℂ)) := by
    rw [show Z i j=_ from kn_actual_positive_chart_pencil_read_exact a x r0 i j]
    unfold knWedge knActualQWedge
    rw [I,I,E,E,H,H]
    push_cast
    rfl
  obtain ⟨_,aQ,bQ⟩:=physical_KN_charge_phase_has_unit_norm_and_prescribed_pair Qe Qm
  rw [←Q] at aQ bQ
  ext i j
  have C : knDyonicOriginalWrittenFaraday P Qe Qm x i j=Qe*(Z i j).re+Qm*(Z i j).im := by
    change ((physicalKNChargePhase Qe Qm)*((P.charge:ℂ)*Z i j)).re=_
    rw [Complex.mul_re,Complex.mul_re,Complex.mul_im]
    simp only [Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,add_zero]
    linear_combination (Z i j).re*aQ+(Z i j).im*bQ
  rw [C,U₂]
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,one_mul,zero_mul,sub_zero,zero_add,add_zero,Re,Im]
  unfold knActualExplicitQFaraday
  change _=Qe*((((r^2-a^2*q^2)*knActualQWedge (knActualQOne 1) (knActualQEta a q) i j)+
        (2*a*r*(-q))*knActualQWedge (knActualQOne 2) (knActualQXi r a) i j)/(knNativeSigma a r (-q))^2)+
      Qm*((-(2*a*r*(-q))*knActualQWedge (knActualQOne 1) (knActualQEta a q) i j+
        (r^2-a^2*q^2)*knActualQWedge (knActualQOne 2) (knActualQXi r a) i j)/(knNativeSigma a r (-q))^2)
  dsimp only [D]
  have S0:r^2+a^2*q^2≠0:=(add_pos_of_pos_of_nonneg (sq_pos_of_pos r0) (mul_nonneg (sq_nonneg _) (sq_nonneg _))).ne'
  simp only [knNormalizedDensity,knNativeSigma,neg_sq]
  field_simp [S0]
  ring

theorem kn_actual_signed_Q_dyonic_is_true_BL_pull_on_same_overlap
    (P:Parameters) (ε Qe Qm:ℝ) (he:ε^2=1) (x:SpaceTimeModel)
    (hx:x∈actualKNPositiveOrientationBox (outer P)) :
    actualCoordinatePull (originalKNSignedToBL P ε) (knDyonicOriginalWrittenFaraday P Qe Qm) x=
      knActualSignedQDyonic P ε Qe Qm x := by
  let f:=originalKNSignedToBL P ε
  let g:=actualKNWrittenMetric P
  let F:=knOriginalWrittenElectricField P
  have fy:=kn_actual_signed_BL_transition_maps_same_exterior P ε hx
  have gd : (g (f x)).det<0:=(kn_offshell_actual_written_metric_lorentz P _ fy).1
  have hj : 0<(actualChartJacobian f x).det := by
    rw [kn_actual_signed_BL_transition_determinant_one P ε x hx.1]
    norm_num
  change actualCoordinatePull f (knDyonicOriginalWrittenFaraday P Qe Qm) x=_
  have H := kn_actual_phase_pull_preserves_same_sign g F f (physicalKNChargePhase Qe Qm) x gd hj
  have E : knDyonicOriginalWrittenFaraday P Qe Qm (f x)=
      knActualChargePhaseOnWrittenField (physicalKNChargePhase Qe Qm) g F (f x) :=
    kn_actual_phase_reads_original_written_charged_pencil P Qe Qm (f x) fy
  have L : actualCoordinatePull f (knDyonicOriginalWrittenFaraday P Qe Qm) x=
      actualCoordinatePull f (knActualChargePhaseOnWrittenField (physicalKNChargePhase Qe Qm) g F) x := by
    unfold actualCoordinatePull
    rw [E]
  rw [L,H]
  have G0 : actualCoordinatePull f g x=knOriginalSignedQMetric P ε x :=
    kn_actual_signed_Q_metric_is_true_BL_pull P ε he x hx
  have F0 : actualCoordinatePull f F x=F x :=
    kn_actual_signed_Q_electric_field_is_true_BL_pull P ε x hx
  unfold knActualSignedQDyonic knActualChargePhaseOnWrittenField hodgeTwo raiseTwo
  rw [G0,F0]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_Q_explicit_dyonic_agrees_with_same_BL_physical_pencil
#print axioms EMClassification.KNConverse.kn_actual_signed_Q_dyonic_is_true_BL_pull_on_same_overlap
