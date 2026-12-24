import TOD2_FORWARD_KN_ACTUAL_ONE_PHYSICAL_ORIENTED_NORMAL_FRAME_SUFFICES_FOR_THE_ROUND_BRANCH_MAXWELL_AND_EINSTEIN_REGISTER_M34
import TOD2_FORWARD_KN_ACTUAL_ROTATING_SOURCE_SECOND_POTENTIAL_AND_THE_TRUE_PURE_ELECTRIC_WEDGE_FORCE_EVERY_RADIAL_ROW_WITHOUT_SETTING_THE_PHYSICAL_SHIFT_TO_ZERO_M38
import integration_tod3.PairedFluxActualHorizontalGaussSlot

/-! Build the actual Gauss spin-cost slot from the same two measured
fields on ONE physical tetrad. On a rotating chart its genuine second
potential then forces all three normal electric rows. No new slot,
identification of normal components, radial differential, or X=0 is
required. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 StationaryTransform StationaryRicci StationaryRotation SpinClifford SpinEnd
  RestHarmonic PairedGeometry SwitchedFlux KNConverse ChartCovariance EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_same_original_physical_Gauss_cost_and_the_actual_complex_potential_suffice_for_all_round_Maxwell_and_Einstein_rows
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (w:E→StationaryTransform.V4) (ws:∀i,ContDiffOn ℝ ∞ (fun z=>w z i) Ω)
    (wt:∀z∈Ω,w z 0=1-registeredAngleD (originalU Er) (Real.pi/2) z)
    (wc:∀z∈Ω,dOne (dChartOne (fun a=>realToComplexSlot (w a)) z)=registeredPrimitiveTheta (originalU Er) H 0 z)
    (x:E) (hx:x∈Ω) (b:E→ℝ) (rp:0<axisRead 1 x)
    (scalar:∀ᶠ z in 𝓝 x,originalU Er z=(Complex.mk (axisRead 1 z) (-(b z)))⁻¹)
    (s:ℝ) (sgn:s=1∨s= -1):
    let U:=originalU Er
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=registeredAngleFirst U Φ F H W (Real.pi/2)
    let B:=registeredAngleSecond U H W (Real.pi/2)
    let N:=restMassTrueGraphLapse G x
    let n:=restMassTrueGraphNormal G x
    ∀(J:FourMatrix) (K:M3) (X c:PairedGeometry.V3) (a j p m:ℝ),
    ηLorentzFour=J.transpose*G x*J → 0<s*J.det → J 0 0=N⁻¹ → (∀i:Ix3,J 0 i.succ=0) → J *ᵥ frameUnit 0=n.ofLp →
    let I:=actualPairElectricWritten (readRealTwo A) x J
    let I':=actualPairMagneticWritten G (readRealTwo A) x J s
    let M:=actualPairMagneticWritten G (readRealTwo B) x J s
    ∀(np:0<N) (nm:N≤m) (mp:0<m) (mass:m=p+1-(a^2+j^2)/2)
      (inv:sq3 X+(b x)^2=1+N^2-p^2-(a^2+j^2)) (curv:M+qRaw a j I I'=m • c),
    defectQuadratic (actualPairedSlotOfSameFields K X c I I' M a j p N m (b x) np.le nm mp mass inv curv)=0 →
    A x=0 ∧ readRealTwo A x=0 ∧ readRealTwo B x=actualKNSeedElectricTwo ∧ IsWrittenSelfDual G A x ∧
      IsWrittenSelfDual G B x ∧ (∀i j,ricci G x i j=2*emStress G (readRealTwo B) x i j) := by
  intro U W G A B N n J K X c a j p m gj js j0 jS jn I I' M np nm mp mass inv curv zero
  let S:=actualPairedSlotOfSameFields K X c I I' M a j p N m (b x) np.le nm mp mass inv curv
  have nz₀:Complex.mk (axisRead 1 x) (-(b x))≠0:=fun e=>rp.ne' (congrArg Complex.re e)
  have un:U x≠0:=by rw [show U x=_ from scalar.self_of_nhds];exact inv_ne_zero nz₀
  have e₁ (i:Ix3):S.E₁ i= -((J.transpose*readRealTwo A x*J) 0 i.succ):=rfl
  have b₁ (i:Ix3):S.B₁ i= -((J.transpose*physicalPointDual (G x) (readRealTwo A x) s*J) 0 i.succ):=rfl
  have b₂ (i:Ix3):S.magnetic i= -((J.transpose*physicalPointDual (G x) (readRealTwo B x) s*J) 0 i.succ):=rfl
  obtain ⟨_,_,_,_,mag⟩:=actual_same_paired_defect_zero_erases_original_fields S zero
  have cr (i:Ix3):(J.transpose*physicalPointDual (G x) (readRealTwo B x) s*J) 0 i.succ=0:=by
    have e:=b₂ i;rw [mag,Pi.zero_apply] at e;linarith only [e]
  obtain ⟨phys,_,_,_,sk⟩:=actual_recovery_prescribed_zero_angle_rotation_has_both_complex_duals Ω g Er Φ F H P w ws wt wc x hx un
  have alt (i k:Ix4):readRealTwo B x i k= -readRealTwo B x k i:=congrArg Complex.re (sk i k)
  let E₂:=fun v=> -frameTwoEval (readRealTwo B x) n.ofLp v
  have pure (v q:Ix4→ℝ):frameTwoEval (readRealTwo B x) v q= -N*(v 0*E₂ q-q 0*E₂ v):=by
    have h:=actual_recovery_same_adapted_second_is_negative_clock_wedge_normal_electric
      (G x) (readRealTwo B x) J s N sgn phys.1.1 js gj alt np.ne' j0 jS cr v q
    simpa only [jn] using h
  have time:=kn_actual_rotating_registered_second_potential_in_an_original_angular_box_determines_its_time_row_without_a_shift_assumption
    Ω g Er Φ F H P w ws wt wc x hx b rp scalar
  have rad:=kn_actual_the_rotating_pure_electric_twoform_time_row_is_the_physical_lapse_times_normal_field_even_when_the_shift_does_not_vanish
    (readRealTwo B) x N E₂ pure time
  exact kn_actual_a_single_true_oriented_tetrad_and_its_own_original_spin_cost_recover_the_round_Maxwell_and_Einstein_equations
    Ω g Er Φ F H P w ws wt wc x hx un s sgn np.ne' J S gj js j0 jS jn zero e₁ b₁ b₂ rad

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_original_physical_Gauss_cost_and_the_actual_complex_potential_suffice_for_all_round_Maxwell_and_Einstein_rows
