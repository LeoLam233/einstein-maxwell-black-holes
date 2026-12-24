import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_ZERO_SPIN_GAUSS_FRAME_ON_THE_HORIZONTAL_CUT_ITSELF_PAYS_POSITIVITY_OF_EVERY_SPATIAL_DIRECTION_WITHOUT_ANOTHER_SECTION_METRIC_OR_A_SEPARATE_POSITIVITY_INPUT_M88
import TOD2_FORWARD_KN_ACTUAL_THE_TWO_GENUINE_ER_NST_CONSTANTS_FIX_THE_TRUE_PHYSICAL_SPIN_FRAME_ROTATION_NORM_AND_FORCE_BOTH_SHIFT_AND_B_TO_VANISH_IN_THE_ZERO_CASE_M51
import integration_tod3.RecoveryActualTrueProductOrientedNormalFrame
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford PairedGeometry StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5850000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace E M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

open EMClassification.PairedFlux SpinEnd SwitchedFlux KNConverse

def knActualOneDiracSlotReadsActualShapeBothPairsAndCurvature
    (S:ActualPairSlot) (G F₁ F₂:Cov2) (Ω₀:E→SpinRealMatrix) (sg:ℝ) (V₁ V₂:E→ℂ) (y:E):Prop:=
  let N:=restMassTrueGraphLapse G y
  let n:=restMassTrueGraphNormal G y
  S.n=N ∧ S.a=(V₁ y).re ∧ S.j=(V₁ y).im ∧ S.p= -(V₂ y).re ∧
  ∃J:FourMatrix,ηLorentzFour=J.transpose*G y*J ∧ 0<sg*J.det ∧ (∀i:Ix3,J 0 i.succ=0) ∧ J *ᵥ frameUnit 0=n.ofLp ∧
    let L:=actualRecoveryNativeSpatialFrameBlock J
    matrixSq (L.transpose*knActualNativeOriginalSliceCoordinateShape G y*L)=S.K₂ ∧ actualPairElectricWritten F₁ y J=S.E₁ ∧
    actualPairMagneticWritten G F₁ y J sg=S.B₁ ∧ actualPairMagneticWritten G F₂ y J sg=S.magnetic ∧
    actualRecoveryNativeCurvatureInTrueFrame (Ω₀ y) J=S.c

theorem kn_actual_the_same_measured_Dirac_defect_on_one_true_horizontal_cut_already_supplies_the_full_nonstatic_Gauss_equality_in_its_original_Lorentz_frame_with_no_second_mass_comparison_or_spatial_W_registration
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F Hc:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F Hc)
    (safe:∀z∈Ω,0<1+g z 0 0) (y:E) (hy:y∈Ω) (sg:ℝ) (sig:sg=1∨sg= -1) (S:ActualPairSlot) (zero:defectQuadratic S=0):
    let U:=originalU Er
    let w:=actualRecoveryNativeGaugeFromOldMetric g (registeredAngleD U (Real.pi/2))
    let W:=fun _:ℝ=>w
    let G:=registeredAngleMetric g U W (Real.pi/2)
    let A:=readRealTwo (registeredAngleFirst U Φ F Hc W (Real.pi/2))
    let B:=readRealTwo (registeredAngleSecond U Hc W (Real.pi/2))
    let C:=actualRecoveryPrescribedNativeSpatialCurvature w U Hc
    let V₁:=fun z=>Φ z/U z
    let V₂:=knActualOriginalReducedSecondPotential Er
    knActualOneDiracSlotReadsActualShapeBothPairsAndCurvature S G A B C sg V₁ V₂ y →
      knActualFullyMeasuredPhysicalGaussAt G A B C sg V₁ V₂ y:=by
  intro U w W G A B C V₁ V₂ rd
  let N:=restMassTrueGraphLapse G y
  let h:=restMassPhysicalSpatialBlock G y
  let X:=actualRecoveryTrueProductShift G y
  let a:=(V₁ y).re
  let j:=(V₁ y).im
  let p:= -(V₂ y).re
  let b:=(V₂ y).im
  let m:=p+1-(a^2+j^2)/2
  obtain ⟨sn,sa,sj,sp,J,gram,orient,horiz,normJ,kread,eread,bread,b2read,cread⟩:=rd
  let L:=actualRecoveryNativeSpatialFrameBlock J
  let v:=L⁻¹ *ᵥ X.ofLp
  have lu:=actual_recovery_a_genuine_adapted_frame_restricts_to_an_invertible_spatial_coframe J sg orient horiz
  obtain ⟨gg,pos⟩:=kn_actual_the_genuine_horizontal_four_frame_already_makes_the_true_spatial_metric_positive_in_every_direction_with_no_extra_normalization_hypothesis G y J sg gram orient horiz
  obtain ⟨conn,lor,sy,_,_⟩:=kn_actual_the_canonical_full_Levi_Civita_and_every_original_native_primitive_component_are_computed_from_the_true_old_rotating_chart Ω g Er Φ F Hc P safe y hy pos
  obtain ⟨np,J₀,_,_,jfirst,_,norm₀⟩:=actual_recovery_same_spacelike_section_has_original_oriented_normal_frame G y conn lor sy pos sg sig
  have first:J 0 0=N⁻¹:=by
    have c:=congrFun (normJ.trans norm₀.symm) (0:Ix4)
    have col(T:FourMatrix):(T *ᵥ frameUnit 0) 0=T 0 0:=by simp [Matrix.mulVec,dotProduct,frameUnit,Pi.single_apply,mul_ite]
    rw [col,col] at c;exact c.trans jfirst
  change S.n=N at sn
  change S.a=a at sa
  change S.j=j at sj
  have sm:S.m=m:=by rw [S.m_exact,sa,sj,sp]
  have nm:N≤m:=by rw [←sm,←sn];exact S.lapse_compare
  have mp:0<m:=sm ▸ S.m_pos
  have read:L *ᵥ v=X.ofLp:=by change L *ᵥ (L⁻¹ *ᵥ X.ofLp)=X.ofLp;rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ lu,Matrix.one_mulVec]
  have jv:L.transpose *ᵥ (h *ᵥ (L *ᵥ v))=v:=by rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,gg,Matrix.one_mulVec]
  have comm(l r:Tangent):dot3 l r=dot3 r l:=by simp only [dot3];ring
  have price:endMatrixPair h X X=sq3 v:=by
    calc
      _=spinPhysicalQuadratic h X.ofLp:=by unfold endMatrixPair spinPhysicalQuadratic;exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
      _=sq3 v:=by rw [SpinEnd.actual_spin_physical_quadratic_reads_dot_mulVec,←read,comm,←SpinEnd.actual_spin_transpose_pairing_mulVec,jv];rfl
  have book:=(kn_actual_genuine_regular_Ernst_chart_identifies_the_length_of_the_original_shift_and_both_rotating_scalar_balances_without_an_external_norm_registration Ω g Er Φ F Hc P safe y hy pos).2.2
  have hq:Complex.normSq (V₁ y)=a^2+j^2:=by change _=(V₁ y).re^2+(V₁ y).im^2;rw [Complex.normSq_apply];ring
  change endMatrixPair h X X+b^2+Complex.normSq (V₁ y)+(p^2-N^2)=1 at book
  rw [price,hq] at book
  have iv:sq3 v+b^2=1+N^2-p^2-(a^2+j^2):=by linarith only [book]
  have cv:actualPairMagneticWritten G B y J sg+qRaw a j (actualPairElectricWritten A y J) (actualPairMagneticWritten G A y J sg)=m • actualRecoveryNativeCurvatureInTrueFrame (C y) J:=by
    rw [b2read,eread,bread,cread,←sm,←sa,←sj,S.B_exact];abel
  refine ⟨J,gram,orient,first,horiz,normJ,np,nm,mp,iv,cv,?_⟩
  change matrixSq (L.transpose*knActualNativeOriginalSliceCoordinateShape G y*L)+sq3 (actualPairElectricWritten A y J)+sq3 (actualPairMagneticWritten G A y J sg)+sq3 (actualRecoveryNativeCurvatureInTrueFrame (C y) J)=0
  rw [kread,eread,bread,cread];exact zero

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_measured_Dirac_defect_on_one_true_horizontal_cut_already_supplies_the_full_nonstatic_Gauss_equality_in_its_original_Lorentz_frame_with_no_second_mass_comparison_or_spatial_W_registration
