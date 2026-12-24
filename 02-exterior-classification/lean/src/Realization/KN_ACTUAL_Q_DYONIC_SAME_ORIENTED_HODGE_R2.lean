
import TOD2_REALIZATION_KN_ACTUAL_Q_EXPLICIT_DYONIC_PENCIL_R5
import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_PENCIL_SELF_DUAL_R11
import TOD4_HODGE_ALL_SLOT_COVARIANCE_R2

/-! Unit and dyonic pencils are each other's exact original physical
Hodge pair. The unit identity is off-shell in the supplied geometry;
it requires neither a positive charge nor auxiliary Maxwell equations. -/
namespace EMClassification.KNConverse
open Set Function ConverseGlue Tod4 EMClassification.Tod3.StationaryTransform
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

theorem kn_actual_Q_pencil_has_exact_unit_real_and_imaginary_rows
    (a:ℝ) (x:SpaceTimeModel) (r0:0<axisRead 1 x) :
      readRealTwo (actualKNWrittenPencil a) x=knActualExplicitQFaraday a 1 0 x ∧
      readImagTwo (actualKNWrittenPencil a) x=knActualExplicitQFaraday a 0 1 x := by
  let r:=axisRead 1 x
  let q:=axisRead 2 x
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

  have S0:r^2+a^2*q^2≠0:=(add_pos_of_pos_of_nonneg (sq_pos_of_pos r0)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))).ne'
  constructor <;> ext i j
  · change (Z i j).re=knActualExplicitQFaraday a 1 0 x i j
    rw [U₂]
    simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,one_mul,zero_mul,sub_zero,zero_add,add_zero,Re,Im]
    unfold knActualExplicitQFaraday
    dsimp only [D]
    simp only [knNormalizedDensity,knNativeSigma,neg_sq]
    field_simp [S0]
    ring
  · change (Z i j).im=knActualExplicitQFaraday a 0 1 x i j
    rw [U₂]
    simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,one_mul,zero_mul,sub_zero,zero_add,add_zero,Re,Im]
    unfold knActualExplicitQFaraday
    dsimp only [D]
    simp only [knNormalizedDensity,knNativeSigma,neg_sq]
    field_simp [S0]
    ring

theorem kn_actual_Q_dyonic_explicit_physical_dual_rotates_same_pair
    (P:Parameters) (Qe Qm:ℝ) (x:SpaceTimeModel) (X:x∈actualKNPositiveOrientationBox (outer P)) :
    physicalPointDual (actualKNWrittenMetric P x) (knActualExplicitQFaraday P.spin Qe Qm x) 1=
      knActualExplicitQFaraday P.spin (-Qm) Qe x := by
  let Z:=actualKNWrittenPencil P.spin
  let c:ℂ:=⟨Qe,-Qm⟩
  let W:=fun y=>scaleForm c (Z y)
  let g:=actualKNWrittenMetric P
  obtain ⟨A,B⟩:=kn_actual_Q_pencil_has_exact_unit_real_and_imaginary_rows P.spin x
    (kn_offshell_actual_written_exterior_positivity P x X).1
  have H := actual_writtenSelfDual_complex_scale g Z (fun _=>c) x
      (kn_offshell_actual_positive_pencil_self_dual P x X)
  have R : readRealTwo W x=knActualExplicitQFaraday P.spin Qe Qm x:=by
    ext i j
    have E := congrArg (fun T:Matrix Ix4 Ix4 ℝ=>T i j) A
    have M := congrArg (fun T:Matrix Ix4 Ix4 ℝ=>T i j) B
    change (Z x i j).re=knActualExplicitQFaraday P.spin 1 0 x i j at E
    change (Z x i j).im=knActualExplicitQFaraday P.spin 0 1 x i j at M
    change (c*Z x i j).re=_
    rw [Complex.mul_re,show c.re=Qe from rfl,show c.im= -Qm from rfl,E,M]
    unfold knActualExplicitQFaraday
    ring
  have I : readImagTwo W x=knActualExplicitQFaraday P.spin (-Qm) Qe x:=by
    ext i j
    have E := congrArg (fun T:Matrix Ix4 Ix4 ℝ=>T i j) A
    have M := congrArg (fun T:Matrix Ix4 Ix4 ℝ=>T i j) B
    change (Z x i j).re=knActualExplicitQFaraday P.spin 1 0 x i j at E
    change (Z x i j).im=knActualExplicitQFaraday P.spin 0 1 x i j at M
    change (c*Z x i j).im=_
    rw [Complex.mul_im,show c.re=Qe from rfl,show c.im= -Qm from rfl,E,M]
    unfold knActualExplicitQFaraday
    ring
  ext i j
  rw [←R,show physicalPointDual (g x) (readRealTwo W x) 1 i j=
    1*hodgeTwo g (readRealTwo W) x i j from physicalPointDual_eq_coord g (readRealTwo W) x 1 i j,
    one_mul,←I]
  exact congrArg (fun T:Matrix Ix4 Ix4 ℝ=>T i j) H.1

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_Q_pencil_has_exact_unit_real_and_imaginary_rows
#print axioms EMClassification.KNConverse.kn_actual_Q_dyonic_explicit_physical_dual_rotates_same_pair
