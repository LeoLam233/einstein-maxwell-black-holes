
import TOD2_REALIZATION_KN_ACTUAL_COMPACT_TRUE_STATIONARY_FIRST_SLOT_PROFILES_R7
import TOD2_REALIZATION_KN_ACTUAL_COMPACT_INVERSE_WEIGHT_TWO_MIXED_R3
import TOD2_REALIZATION_ACTUAL_NORMAL_FROM_SAME_INVERSE_CLOCK_ROW_R2

/-! The same native future-normal second form is exactly q³ times
one smooth compact coefficient. This pays both actual AF K slots
without replacing them by arbitrary asymptotic data. -/
namespace EMClassification.KNConverse
open Set Function Filter Matrix ConverseGlue
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2350000

def knActualCompactCutSecondProfile (P:Parameters) (i j:Ix3) (z:ℝ×SpaceModel) : ℝ :=
  knActualCompactClockLapse P z *
    (((knActualCompactPhysicalMatrix P z)⁻¹) 0 0*
      (knActualCompactMixedFirstJetProfile P j i z+knActualCompactMixedFirstJetProfile P i j z)+
    z.1*(∑ k:Ix3,knActualCompactMixedInverseProfile P z k*
      (knActualCompactSpaceFirstJetProfile P k j i z+knActualCompactSpaceFirstJetProfile P k i j z-
        knActualCompactSpaceFirstJetProfile P i j k z)))/2

set_option backward.isDefEq.respectTransparency false in
theorem kn_actual_same_affine_cut_second_form_exact_compact_profile
    (P:Parameters) (τ:ℝ) (x:SpaceModel) (X:x≠0)
    (Z:originalActualRadiusDirection x∈knActualCompactADMRoom P) (i j:Ix3) :
    let G:=knActualCompactWrittenMetric P
    let b:=originalActualAffineCartesianTimeSlice τ
    let N:=originalActualInverseClockNormal (G (b x))
    secondCoord G b (fun _=>N) x i j=
      (actualReciprocalRadius x)^3*knActualCompactCutSecondProfile P i j (originalActualRadiusDirection x) := by
  intro G b N
  let z:=b x
  let p:=originalActualRadiusDirection x
  let q:=actualReciprocalRadius x
  let A:=knActualCompactPhysicalMatrix P p
  have X₀:knActualCartesianSpatialCL z=x:=(kn_actual_cartesian_projection_of_same_axes τ x 0).2.2
  have X₁:spatialOf z=x:=(kn_actual_shifted_Cartesian_spatial_projection_is_published z).symm.trans X₀
  have Ga:G z=A:=by
    change knActualCompactMetricSlots P (‖spatialOf z‖⁻¹) (WithLp.ofLp (originalActualEuclideanDirection (spatialOf z)))=_
    rw [X₁]
    rfl
  have D:IsUnit (G z).det:=by rw [Ga]; exact isUnit_iff_ne_zero.mpr Z.1.2.1
  have H:((G z)⁻¹) 0 0<0:=by rw [Ga]; exact Z.2.2
  obtain ⟨_,L,_,_,_⟩:=original_actual_inverse_clock_true_normal_and_lowered_row (G z) D H
  have t:= (kn_actual_same_compact_stationary_metric_derivatives_exact P τ x X Z i j i).2.2
  have T := original_actual_affine_Cartesian_cut_K_reads_same_native_stationary_rows
    G τ x N (originalActualInverseClockLapse (G z)) i j L t
  have M (k i:Ix3) : chartPartial (fun y=>G y 0 k.succ) z i.succ=
      q^3*knActualCompactMixedFirstJetProfile P k i p:=
    (kn_actual_same_compact_stationary_metric_derivatives_exact P τ x X Z 0 k i).1
  have S (a k i:Ix3) : chartPartial (fun y=>G y a.succ k.succ) z i.succ=
      q^2*knActualCompactSpaceFirstJetProfile P a k i p:=
    (kn_actual_same_compact_stationary_metric_derivatives_exact P τ x X Z a k i).2.1
  rw [T]
  change originalActualInverseClockLapse (G z)*
    ((((G z)⁻¹) 0 0)*(chartPartial (fun y=>G y 0 j.succ) z i.succ+
      chartPartial (fun y=>G y 0 i.succ) z j.succ)+
    ∑ k:Ix3,((G z)⁻¹) 0 k.succ*
      (chartPartial (fun y=>G y k.succ j.succ) z i.succ+
       chartPartial (fun y=>G y k.succ i.succ) z j.succ-
       chartPartial (fun y=>G y i.succ j.succ) z k.succ))/2=_
  rw [M j i,M i j]
  simp_rw [S]
  rw [Ga]
  have row (k:Ix3):((A⁻¹) 0 k.succ)=q^2*knActualCompactMixedInverseProfile P p k:=
    kn_actual_same_compact_inverse_mixed_row_factors P p Z.1 k
  simp_rw [row]
  have C : (∑k:Ix3,q^2*knActualCompactMixedInverseProfile P p k*
      (q^2*knActualCompactSpaceFirstJetProfile P k j i p+
       q^2*knActualCompactSpaceFirstJetProfile P k i j p-
       q^2*knActualCompactSpaceFirstJetProfile P i j k p))=
      q^4*(∑k:Ix3,knActualCompactMixedInverseProfile P p k*
        (knActualCompactSpaceFirstJetProfile P k j i p+
         knActualCompactSpaceFirstJetProfile P k i j p-
         knActualCompactSpaceFirstJetProfile P i j k p)):=by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun _ _=>?_ )
    ring
  rw [C]
  unfold knActualCompactCutSecondProfile
  change knActualCompactClockLapse P p*(_+_)/2=_
  dsimp only [A,p,q,originalActualRadiusDirection,actualReciprocalRadius]
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_same_affine_cut_second_form_exact_compact_profile
