import TOD2_REALIZATION_KN_OFFSHELL_DENSITY_ETA_COMPLEX_IDENTITY_R4
import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_DENSITY_ETA_FIRST_JET_R5
import TOD2_REALIZATION_KN_OFFSHELL_POSITIVE_CHART_PENCIL_VALUE_R7

/-! C30R's original d(Dη) equality in actual coordinate derivatives.
The same equality feeds the true normalized rotation primitive
and, after a genuine product rule, the original Killing two-form. -/
namespace EMClassification.KNConverse
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
noncomputable section
set_option autoImplicit false

private theorem star_kn_original_coordinate_covector (i j:KIx) :
    star (knCot i j)=knCot i j := by
  by_cases h:j=i <;> simp [knCot,h]

private theorem star_kn_original_eta_covector (a x:ℝ) (i:KIx) :
    star (knEta a x i)=knEta a x i := by
  fin_cases i <;> simp [knEta,knCot]

private theorem star_kn_original_xi_covector (r a:ℝ) (i:KIx) :
    star (knXi r a i)=knXi r a i := by
  fin_cases i <;> simp [knXi,knCot]

theorem kn_actual_written_density_eta_curl
    (a:ℝ) (y:SpaceTimeModel) (r0:0<axisRead 1 y) (i j:KIx) :
    let U := knWrittenComplexU a y
    let P := actualKNWrittenPencil a y i j
    dOne (dChartOne (knWrittenDensityEta a) y) i j= -(star U*P+U*star P) := by
  let r := axisRead 1 y
  let x := -axisRead 2 y
  let u := knWrittenComplexU a y
  let D := knWrittenComplexDensity a y
  let e := knEta a x
  let v := knXi r a
  let R := knCot 1
  let Q := knCot 2
  let B := knCot 3
  let C := knWedge R e i j
  let X := knWedge Q v i j
  have u0 : u=knNormalizedComplexInv r a x := kn_actual_written_positive_oriented_U_read a y
  have x0 : knWrittenAngularX y=(x:ℂ) := (kn_actual_written_angular_X_read_and_dSlot y i).1
  have E (b:KIx) : knWrittenEta a b y=e b := kn_actual_written_eta_read_positive_angle a y b
  have Rel : Complex.I*(u-star u)*knSigmaC r a x=2*(a:ℂ)*(x:ℂ) := by
    rw [u0]
    simpa only [knSigmaC,Complex.ofReal_mul,Complex.ofReal_ofNat] using
      kn_original_imaginary_reciprocal_sigma_identity r a x r0
  have Xi (b:KIx) : v b=knSigmaC r a x*B b-(a:ℂ)*e b :=
    eq_sub_of_add_eq (kn_offshell_original_eta_xi_read_same_sigma r a x b)
  have P : actualKNWrittenPencil a y i j=u^2*(C+Complex.I*X) :=
    kn_actual_positive_chart_pencil_read_exact a y r0 i j
  have starI : star Complex.I= -Complex.I := by simp
  have starA : star (a:ℂ)=(a:ℂ) := by simp
  have starArg (b:KIx) : star (knWrittenArgumentSlot a b)=R b+Complex.I*(a:ℂ)*Q b := by
    unfold knWrittenArgumentSlot R Q
    simp only [star_sub,star_mul,starI,starA,star_kn_original_coordinate_covector]
    ring
  have starC : star C=C := by
    unfold C knWedge R e
    simp only [star_sub,star_mul,star_kn_original_coordinate_covector,star_kn_original_eta_covector]
    ring
  have starX : star X=X := by
    unfold X knWedge Q v
    simp only [star_sub,star_mul,star_kn_original_coordinate_covector,star_kn_original_xi_covector]
    ring
  have L := kn_original_density_eta_complex_slot_identity u (star u) D a x
    (knSigmaC r a x) (R i) (R j) (Q i) (Q j) (e i) (e j) (B i) (B j) Rel
  change dOne (dChartOne (knWrittenDensityEta a) y) i j=
    -(star u*actualKNWrittenPencil a y i j+u*star (actualKNWrittenPencil a y i j))
  unfold dOne dChartOne
  rw [(kn_actual_written_density_eta_first a y r0 i j).2,(kn_actual_written_density_eta_first a y r0 j i).2,
    E,E,x0,P]
  change (-D*(u*knWrittenArgumentSlot a i+star (u*knWrittenArgumentSlot a i))*e j+
    D*(-2*(a:ℂ)*(x:ℂ)*Q i*B j))-
    (-D*(u*knWrittenArgumentSlot a j+star (u*knWrittenArgumentSlot a j))*e i+
      D*(-2*(a:ℂ)*(x:ℂ)*Q j*B i))=_
  simp only [star_mul,star_add,star_pow,starC,starX,starI,starArg]
  have B₀ (k:KIx) : (R k+Complex.I*(a:ℂ)*Q k)*star u=star u*(R k+Complex.I*(a:ℂ)*Q k) := mul_comm _ _
  have C₀ : (C+X * -Complex.I)*(star u)^2=(star u)^2*(C-Complex.I*X) := by ring
  rw [B₀,B₀,C₀]
  change _= -(star u*(u^2*(C+Complex.I*X))+u*((star u)^2*(C-Complex.I*X)))
  have LR : (-D*(u*knWrittenArgumentSlot a i+star u*(R i+Complex.I*(a:ℂ)*Q i))*e j+
    D*(-2*(a:ℂ)*(x:ℂ)*Q i*B j))-
    (-D*(u*knWrittenArgumentSlot a j+star u*(R j+Complex.I*(a:ℂ)*Q j))*e i+
      D*(-2*(a:ℂ)*(x:ℂ)*Q j*B i))= -D*(u*(C+Complex.I*X)+star u*(C-Complex.I*X)) := by
    unfold C X knWedge knWrittenArgumentSlot R Q
    rw [Xi,Xi]
    exact L
  rw [LR]
  unfold D knWrittenComplexDensity
  change -(u*star u)*(u*(C+Complex.I*X)+star u*(C-Complex.I*X))=_
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_written_density_eta_curl
