import TOD2_FORWARD_KN_ACTUAL_ROTATING_THE_GENUINE_ORIGINAL_MAXWELL_FIELD_AND_ITS_SAME_ORIENTED_HODGE_BY_ONE_REAL_UNIT_PHASE_PRESERVES_ALL_TEN_PHYSICAL_EINSTEIN_STRESS_COMPONENTS_M83
import integration_tod3.StationaryActualOriginalChartProduction
import integration_tod3.StationaryActualWrittenSelfDual
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 StationaryRicci StationaryTransform ChartCovariance StationaryPrimitive
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
local notation "E" => SpaceTimeModel

theorem kn_actual_every_original_two_form_derivative_in_a_fixed_complex_electromagnetic_phase_is_the_same_physical_derivative_in_that_phase
    (c:ℂ) (f:E→ℂ) (z:E) (i:Ix4) (d:DifferentiableAt ℝ f z):
    dSlot (fun y=>c*f y) z i=c*dSlot f z i:=by
  rw [dSlot_mul (f:=fun _=>c) (g:=f) i (differentiableAt_const c) d,actual_dSlot_const,zero_mul,zero_add]

theorem kn_actual_a_constant_unit_electromagnetic_phase_preserves_the_complete_genuine_original_rotation_chart_and_its_Einstein_equation_on_the_oriented_DOC_alone
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F C:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F C)
    (u v:ℝ) (cs:u^2+v^2=1):
    let c:=Complex.mk u v
    ActualOriginalRotationChart Ω g Er (fun z=>c*Φ z) (fun z=>scaleForm c (F z)) C:=by
  intro c
  have op:=P.ernst.isOpen
  have nc:Complex.normSq c=1:=by change u*u+v*v=1;nlinarith only [cs]
  have starc:star c*c=1:=by
    apply Complex.ext
    · change u*u-(-v)*v=1;nlinarith only [cs]
    · change u*v+(-v)*u=0;ring
  have sa(cφ f:ℂ):2*star (c*cφ)*(c*f)=2*star cφ*f:=by
    rw [star_mul]
    calc
      _=(star c*c)*(2*star cφ*f):=by ring
      _=_:=by rw [starc,one_mul]
  have df(i j:Ix4) (z:E) (hz:z∈Ω):DifferentiableAt ℝ (fun w=>F w i j) z:=((P.FSmooth i j z hz).contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
  have rr(z:E):readRealTwo (fun z=>scaleForm c (F z)) z=u • readRealTwo F z+(-v) • readImagTwo F z:=by
    ext i j
    change (c*F z i j).re=u*(F z i j).re+-v*(F z i j).im
    rw [Complex.mul_re]
    change u*(F z i j).re-v*(F z i j).im=_
    ring
  refine {P with
    phiSmooth:=contDiffOn_const.mul P.phiSmooth
    FSmooth:=fun i j=>contDiffOn_const.mul (P.FSmooth i j)
    Fskew:=?_
    Fdual:=fun z hz=>actual_writtenSelfDual_complex_scale g F (fun _=>c) z (P.Fdual z hz)
    Fclosed:=?_
    Fcontract:=?_
    fErnst:=?_
    correctedKilling:=?_
    Einstein:=?_}
  · intro z hz i j
    change c*F z i j= -(c*F z j i)
    rw [P.Fskew z hz i j,mul_neg]
  · intro z hz
    funext i j k
    have h:=congrFun (congrFun (congrFun (P.Fclosed z hz) i) j) k
    change dSlot (fun y=>c*F y j k) z i+dSlot (fun y=>c*F y k i) z j+dSlot (fun y=>c*F y i j) z k=0
    rw [kn_actual_every_original_two_form_derivative_in_a_fixed_complex_electromagnetic_phase_is_the_same_physical_derivative_in_that_phase c _ _ _ (df j k z hz),kn_actual_every_original_two_form_derivative_in_a_fixed_complex_electromagnetic_phase_is_the_same_physical_derivative_in_that_phase c _ _ _ (df k i z hz),kn_actual_every_original_two_form_derivative_in_a_fixed_complex_electromagnetic_phase_is_the_same_physical_derivative_in_that_phase c _ _ _ (df i j z hz)]
    change dSlot (fun y=>F y j k) z i+dSlot (fun y=>F y k i) z j+dSlot (fun y=>F y i j) z k=0 at h
    linear_combination c*h
  · intro z hz
    funext i
    have h:=congrFun (P.Fcontract z hz) i
    have dp:DifferentiableAt ℝ Φ z:=((P.phiSmooth z hz).contDiffAt (op.mem_nhds hz)).differentiableAt (by simp)
    change (∑k,realToComplexSlot stationTime k*(c*F z k i))=dSlot (fun y=>c*Φ y) z i
    rw [kn_actual_every_original_two_form_derivative_in_a_fixed_complex_electromagnetic_phase_is_the_same_physical_derivative_in_that_phase c Φ z i dp]
    change (∑k,realToComplexSlot stationTime k*F z k i)=dSlot Φ z i at h
    rw [←h,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _=>by ring)
  · intro z hz
    rw [Complex.normSq_mul,nc,one_mul]
    exact P.fErnst z hz
  · intro z hz i j
    change (C z i j+2*star (c*Φ z)*(c*F z i j)).re=_
    rw [sa];exact P.correctedKilling z hz i j
  · intro z hz i j
    obtain ⟨J,ju,gm⟩:=P.ernst.frame z hz
    have hd:physicalPointDual (g z) (readRealTwo F z) 1=readImagTwo F z:=by
      ext a b
      rw [physicalPointDual_eq_coord,one_mul,(P.Fdual z hz).1]
    have alt(a b:Ix4):readRealTwo F z a b= -readRealTwo F z b a:=congrArg Complex.re (P.Fskew z hz a b)
    have stress:=kn_actual_one_oriented_Lorentz_frame_and_the_actual_physical_Hodge_prove_full_Maxwell_stress_invariance_under_every_real_duality_angle (g z) (readRealTwo F z) J 1 (Or.inl rfl) ju gm alt u (-v) (by nlinarith only [cs])
    rw [hd,←rr z] at stress
    rw [P.Einstein z hz i j,←emStressPointMatrix_is_actual,←emStressPointMatrix_is_actual,stress]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_constant_unit_electromagnetic_phase_preserves_the_complete_genuine_original_rotation_chart_and_its_Einstein_equation_on_the_oriented_DOC_alone
