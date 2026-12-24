import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_KILLING_CURL_READ_R11
import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_WRITTEN_DATA_R13
import TOD2_REALIZATION_KN_OFFSHELL_KILLING_COMPLEX_WEIGHT_IDENTITY_R2

/-! The same original g and Maxwell field satisfy the actual
off-shell correction Re(H+2 Φbar F)=d(gT) in C30R L5461–5468.
This is the last equation in the true off-shell rotation input. -/
namespace EMClassification.KNConverse
open Set Filter Function Tod4
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
open EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem kn_actual_offshell_corrected_Killing_is_original
    (P:Parameters) (M1:P.M=1) (y:SpaceTimeModel) (hy:y∈actualKNPositiveOrientationBox (outer P))
    (i j:KIx) :
    (actualKNWrittenCorrected P y i j+2*star (actualKNWrittenPhi P y)*actualKNWrittenEM P y i j).re=
      writtenZetaExterior (writtenStationaryY (actualKNWrittenMetric P)) y i j := by
  let r := axisRead 1 y
  let a := P.spin
  let x := -axisRead 2 y
  let β := P.charge
  let U := knWrittenComplexU a y
  let V := star U
  let C := knWedge (knCot 1) (knEta a x) i j
  let X := knWedge (knCot 2) (knXi r a) i j
  let W := actualKNWrittenPencil a y i j
  have r0 : 0<r := (kn_offshell_actual_written_exterior_positivity P y hy).1
  have I : W=U^2*(C+Complex.I*X) := kn_actual_positive_chart_pencil_read_exact a y r0 i j
  have rc (n k:KIx) : star (knCot n k)=knCot n k := by
    by_cases h:k=n <;> simp [knCot,h]
  have re (k:KIx) : star (knEta a x k)=knEta a x k := by
    fin_cases k <;> simp [knEta,knCot]
  have rx (k:KIx) : star (knXi r a k)=knXi r a k := by
    fin_cases k <;> simp [knXi,knCot]
  have J : star W=V^2*(C-Complex.I*X) := by
    have C0 : star C=C := by unfold C knWedge;simp only [star_sub,star_mul,rc,re];ring
    have X0 : star X=X := by unfold X knWedge;simp only [star_sub,star_mul,rc,rx];ring
    have i0 : star Complex.I= -Complex.I := by simp
    rw [I]
    simp only [star_mul,star_pow,star_add,C0,X0,i0]
    unfold V
    ring
  have D : U*V=knWrittenComplexDensity a y := rfl
  have UV : 2*(r:ℂ)*(U*V)=U+V := by
    unfold V U
    rw [kn_actual_written_positive_oriented_U_read]
    exact kn_original_normalized_reciprocal_real_weight r a x r0
  have Z : knWrittenTScalar β y=2*(r:ℂ)-(β:ℂ)^2 := by
    unfold knWrittenTScalar r
    push_cast
    rfl
  have K : 2*(U*V)*C-(2*(r:ℂ)-(β:ℂ)^2)*(V*W+U*star W)=
      (((-2+2*(β:ℂ)^2*V)*W+(-2+2*(β:ℂ)^2*U)*star W)/2) := by
    rw [J,I]
    exact kn_original_true_Killing_complex_weight_identity U V r β C X UV
  let L := (-2+2*(β:ℂ)^2*V)*W
  have conj : star L=(-2+2*(β:ℂ)^2*U)*star W := by
    unfold L V
    simp only [star_mul,star_add,star_neg,star_pow,star_star,
      show star (β:ℂ)=(β:ℂ) by simp,
      show star (2:ℂ)=2 by norm_num [Complex.star_def]]
    ring
  have lay (z:ℂ) : ((z+star z)/2).re=z.re := by
    simp [Complex.add_re]
  rw [kn_actual_original_Killing_exterior_is_true_re P M1 y hy i j,
    kn_actual_written_T0_exterior_complex P.spin P.charge y r0 i j]
  change (actualKNWrittenCorrected P y i j+2*star (actualKNWrittenPhi P y)*actualKNWrittenEM P y i j).re=
    (2*knWrittenComplexDensity a y*C-knWrittenTScalar β y*(V*W+U*star W)).re
  rw [←D,Z,K,←conj,lay]
  unfold actualKNWrittenCorrected actualKNWrittenPhi actualKNWrittenEM scaleForm
  change (-2*W+2*star ((β:ℂ)*U)*((β:ℂ)*W)).re=((-2+2*(β:ℂ)^2*V)*W).re
  congr 1
  simp only [star_mul,show star (β:ℂ)=(β:ℂ) by simp]
  unfold V
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_offshell_corrected_Killing_is_original
