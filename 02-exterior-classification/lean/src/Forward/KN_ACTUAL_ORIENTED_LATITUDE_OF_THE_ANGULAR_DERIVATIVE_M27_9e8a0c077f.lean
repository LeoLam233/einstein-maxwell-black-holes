import TOD2_FORWARD_KN_ACTUAL_BOTH_COMPONENTS_OF_THE_RECOVERED_ROUND_COMPLEX_FIELD_ARE_THE_TWO_TRUE_NATIVE_KN_PENCILS_M25
import TOD2_REALIZATION_KN_ACTUAL_Q_BL_FAR_ELECTROVAC_DATA
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The genuinely positive latitude is q=-cos θ. Keeping this minus
sign fixes both the angular derivative column and the magnetic
two-form; it cannot be replaced by an arbitrary handed polar chart. -/
namespace EMClassification.Tod3.Recovery
open Set Function Inverse KNConverse
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
local notation "E" => SpaceTimeModel

def knActualOriginalRoundLatitudePolarVelocity (s:ℝ) (v:E):V4:=
  ![axisRead 0 v,axisRead 1 v,axisRead 2 v/s,axisRead 3 v]

theorem kn_actual_positive_written_latitude_gives_the_original_round_polar_point_and_every_true_angular_vector
    (q φ:ℝ) (Q:q∈Ioo (-1:ℝ) 1) :
    let θ:=Real.arccos (-q)
    let s:=knActualPositiveLatRadius q
    0<s ∧ Real.cos θ= -q ∧ Real.sin θ=s ∧ s^2=1-q^2 ∧
      originalSpherePoint θ φ=knActualPositiveLatSphere q φ ∧
      ∀v:E,knActualRoundNativePolarVelocity θ φ (knActualOriginalRoundLatitudePolarVelocity s v)=
        ((axisRead 0 v,axisRead 1 v),knActualPositiveLatVelocity q φ (axisRead 2 v) (axisRead 3 v)) := by
  intro θ s
  have c:Real.cos θ= -q:=Real.cos_arccos (by linarith only [Q.2]) (by linarith only [Q.1])
  have t:Real.sin θ=s:=by
    change Real.sin (Real.arccos (-q))=Real.sqrt (1-q^2)
    rw [Real.sin_arccos,neg_sq]
  obtain ⟨p,sq,_⟩:=kn_original_positive_latitude_radius_and_unit q φ Q
  have sp:0<s:=p
  have points:originalSpherePoint θ φ=knActualPositiveLatSphere q φ:=by
    simp only [originalSpherePoint,knActualPositiveLatSphere,c,t,s]
  refine ⟨sp,c,t,sq,points,?_⟩
  intro v
  change ((axisRead 0 v,axisRead 1 v),originalSphereVelocity θ φ (axisRead 2 v/s) (axisRead 3 v))=_
  congr 1
  funext i
  fin_cases i <;> simp [knActualPositiveLatVelocity,originalSphereVelocity,c,t,s]
    <;> field_simp [p.ne']

theorem kn_actual_both_oriented_Maxwell_rows_of_the_recognized_round_inverse_read_the_same_native_Q_axes
    (P:Parameters) (β γ:ℝ) (x:E) (Q:axisRead 2 x∈Ioo (-1:ℝ) 1) (rp:0<axisRead 1 x) (i j:Ix4):
    let θ:=Real.arccos (-(axisRead 2 x))
    let s:=knActualPositiveLatRadius (axisRead 2 x)
    let r:=axisRead 1 x
    let v:=knActualOriginalRoundLatitudePolarVelocity s (eAxis i)
    let w:=knActualOriginalRoundLatitudePolarVelocity s (eAxis j)
    let Z:=(β:ℂ)*(knU r P.spin (Real.cos θ))^2*knWedges r P.spin (Real.sin θ) v w
    Real.cos γ*Z.re+Real.sin γ*Z.im=knActualExplicitQFaraday P.spin (β*Real.cos γ) (β*Real.sin γ) x i j ∧
      -(Real.sin γ)*Z.re+Real.cos γ*Z.im=knActualExplicitQFaraday P.spin (-(β*Real.sin γ)) (β*Real.cos γ) x i j := by
  intro θ s r v w Z
  let φ:=axisRead 3 x
  have geo:=kn_actual_positive_written_latitude_gives_the_original_round_polar_point_and_every_true_angular_vector (axisRead 2 x) φ Q
  obtain ⟨_,_,_,_,pos,vel⟩:=geo
  have b:=kn_actual_two_original_round_Maxwell_components_equal_the_both_native_Faraday_rows_at_any_constant_phase r P.spin θ φ β γ rp v w
  change _=knNativeDyonicPencil P.spin r (β*Real.cos γ) (β*Real.sin γ) (originalSpherePoint θ φ)
    (knActualRoundNativePolarVelocity θ φ v) (knActualRoundNativePolarVelocity θ φ w) ∧
    _=knNativeDyonicPencil P.spin r (-(β*Real.sin γ)) (β*Real.cos γ) (originalSpherePoint θ φ)
    (knActualRoundNativePolarVelocity θ φ v) (knActualRoundNativePolarVelocity θ φ w) at b
  rw [pos,show knActualRoundNativePolarVelocity θ φ v=_ from vel (eAxis i),
    show knActualRoundNativePolarVelocity θ φ w=_ from vel (eAxis j)] at b
  exact ⟨b.1.trans (kn_native_Q_explicit_both_charge_fields_match_BL_physical_tangent_axes P _ _ x Q rp i j),
    b.2.trans (kn_native_Q_explicit_both_charge_fields_match_BL_physical_tangent_axes P _ _ x Q rp i j)⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_both_oriented_Maxwell_rows_of_the_recognized_round_inverse_read_the_same_native_Q_axes
