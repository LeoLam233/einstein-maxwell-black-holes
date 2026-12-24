import integration_tod3.PairedFluxActualShiftedKillingNormalRows
import integration_tod3.StationaryActualCanonicalResidualDerivative
import TOD2_FORWARD_KN_ACTUAL_EVERY_PRESCRIBED_CANONICAL_HORIZONTAL_EVENT_HAS_BOTH_EXACT_WRITTEN_HODGES_AND_ALTERNATING_FIELDS_FROM_ITS_POINT_MATCHED_ELECTROVAC_REPRESENTATIVE_WITHOUT_A_GLOBAL_PRIMITIVE_M92
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 StationaryTransform StationaryRicci StationaryRotation KNConverse PairedGeometry SwitchedFlux
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem kn_actual_the_genuine_stationary_electrovac_representative_pays_its_complete_spatial_Killing_exterior_in_any_original_oriented_normal_tetrad_from_the_real_and_dual_parts_of_both_of_its_own_original_transformed_fields
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H)
    (V:CanonicalRotationPrimitive Ω (originalU Er) H) (x:E) (hx:x∈Ω) (un:originalU Er x≠0):
    let U:=originalU Er
    let t:=Real.pi/2
    let G:=registeredAngleMetric g U V.angle t
    let A:=registeredAngleFirst U Φ F H V.angle t
    let B:=registeredAngleSecond U H V.angle t
    let q:=writtenAngleQFirst (U x) (Φ x) t
    let z:=writtenAngleQSecond (U x) t
    ∀J:FourMatrix,0<J.det → ηLorentzFour=J.transpose*G x*J →
      let EE:=actualPairElectricWritten (readRealTwo B) x J
      let B₀:=actualPairMagneticWritten G (readRealTwo B) x J 1
      let E₁:=actualPairElectricWritten (readRealTwo A) x J
      let B₁:=actualPairMagneticWritten G (readRealTwo A) x J 1
      let v:=z.im • EE-z.re • B₀-qRaw q.re q.im E₁ B₁
      ∀i j:Ix3,(J.transpose*writtenKillingTwo G (fun _=>eAxis 0) x*J) i.succ j.succ/2=horizontalCurvatureMatrix v i j:=by
  intro U t G A B q z J plus gram EE B₀ E₁ B₁ v
  have oo:=P.ernst.isOpen
  have chi:chiAngle (U x) t≠0:=(kn_sZero_actual_angle_uses_U _).symm ▸ un
  have dg(y:E) (hy:y∈Ω) (i j:Ix4):DifferentiableAt ℝ (fun p=>g p i j) y:=((P.gSmooth i j y hy).contDiffAt (oo.mem_nhds hy)).differentiableAt (by simp)
  have dr(y:E) (hy:y∈Ω) (i:Ix4):DifferentiableAt ℝ (fun p=>V.angle t p i) y:=(actual_canonical_primitive_reads Ω U H oo V y hy).2.2.1 t i
  have du:=(((actual_originalU_smooth_on Ω Er P.ernst.ernstSmooth) x hx).contDiffAt (oo.mem_nhds hx)).differentiableAt (by simp)
  have sg(i j:Ix4):chartPartial (fun p=>g p i j) x 0=0:=actual_translationInvariant_direction_zero _ _ Ω oo (P.gStationary i j) (fun v hv=>(dg v hv i j).differentiableWithinAt) x hx
  have sv(i:Ix4):chartOnePartial (V.angle t) x 0 i=0:=actual_translationInvariant_direction_zero _ _ Ω oo (V.stationary (Real.cos t) i) (fun v hv=>(dr v hv i).differentiableWithinAt) x hx
  have near:∀ᶠ y in 𝓝 x,y∈Ω:=oo.mem_nhds hx
  have kr:=actual_registered_movedKilling_read g U Φ F H V.angle t x chi
    (near.mono (fun y hy=>(actual_canonical_primitive_reads Ω U H oo V y hy).1 t)) (dg x hx) du (dr x hx) sg sv
    (((actual_canonical_primitive_reads Ω U H oo V x hx).2.2.2.2.1 t).trans (actual_primitiveTheta_as_angle U H t x)) (P.correctedKilling x hx)
  have trueK:=actual_registered_shiftedKilling_is_true_written_exterior g U Φ F H V.angle t x (P.fErnst x hx) chi kr
  have phys:=actual_canonical_Maxwell_read_at Ω g Er Φ F H P V t x hx chi
  have hA:=actual_writtenHodge_as_physicalPoint G A x phys.1.2.2.1.1
  have hB:=actual_writtenHodge_as_physicalPoint G B x phys.2.2.2.1.1
  have alt:=actual_registered_angle_alternating U Φ F H V.angle t x (P.Fskew x hx) (P.ernst.Hskew x hx)
  have ar(i j:Ix4):readRealTwo A x i j= -readRealTwo A x j i:=by simpa only [readRealTwo,Complex.neg_re] using congrArg Complex.re (alt.1 i j)
  have br(i j:Ix4):readRealTwo B x i j= -readRealTwo B x j i:=by simpa only [readRealTwo,Complex.neg_re] using congrArg Complex.re (alt.2 i j)
  have eq(i j:Ix4):writtenKillingTwo G (fun _=>eAxis 0) x i j=2*(q.re*readRealTwo A x i j+q.im*physicalPointDual (G x) (readRealTwo A x) 1 i j-
      (-z.re)*readRealTwo B x i j+z.im*physicalPointDual (G x) (readRealTwo B x) 1 i j):=by
    have aij:physicalPointDual (G x) (readRealTwo A x) 1 i j=(A x i j).im:=congrArg (fun R:FourMatrix=>R i j) hA
    have bij:physicalPointDual (G x) (readRealTwo B x) 1 i j=(B x i j).im:=congrArg (fun R:FourMatrix=>R i j) hB
    rw [aij,bij]
    have h:=trueK i j
    change Real.sin (Real.pi/2)*writtenKillingTwo G (fun _=>eAxis 0) x i j=2*(q.re*(A x i j).re+q.im*(A x i j).im+z.re*(B x i j).re+z.im*(B x i j).im) at h
    simpa only [Real.sin_pi_div_two,one_mul,neg_mul,sub_neg_eq_add,readRealTwo] using h
  have neg:=(actual_canonical_rotation_frame Ω g Er Φ F H P V t x hx chi).1
  have ooJ:0<1*J.det:=by simpa only [one_mul] using plus
  have rr:=actual_shiftedKilling_normal_frame_rows G (readRealTwo B) (readRealTwo A) (fun _=>eAxis 0) x J 1 (-z.re) z.im q.re q.im (Or.inl rfl) neg ooJ gram br ar eq
  intro i j
  simpa only [neg_neg] using rr.2 i j

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_stationary_electrovac_representative_pays_its_complete_spatial_Killing_exterior_in_any_original_oriented_normal_tetrad_from_the_real_and_dual_parts_of_both_of_its_own_original_transformed_fields

