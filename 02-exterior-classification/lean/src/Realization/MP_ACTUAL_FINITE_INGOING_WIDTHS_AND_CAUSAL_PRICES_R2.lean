import TOD2_REALIZATION_MP_ACTUAL_SIGNED_OBSERVER_AND_DUAL_CLOCK_UNIFORM_R6
import TOD2_REALIZATION_MP_ACTUAL_SIGNED_TRUE_KILLING_RADIAL_CLOCK_PRICE_R3
import TOD2_REALIZATION_MP_ACTUAL_FINITE_INGOING_ORIGINAL_ATLAS_TOPOLOGY_R2

/-! All parameters for the same original finite MP ingress can
be chosen simultaneously. Width, actual old separation, positive
observer and real radial price come from the original stars alone. -/
namespace EMClassification.MPCenters
open Set Function KNConverse ConverseGlue
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {k:ℕ}

structure OriginalMPFiniteIngoingData (P:MPCenters k) where
  maxWidth:ℝ
  maxWidth_pos:0<maxWidth
  maxWidth_le_one:maxWidth≤1
  center_sep:∀i j:Fin k,i≠j→2*maxWidth<‖P.center i-P.center j‖
  width:Fin k→ℝ
  clock:Fin k→ℝ
  width_pos:∀i,0<width i
  width_le:∀i,width i≤maxWidth
  clock_pos:∀i,0<clock i
  polarAnchor:KNUnitDirection
  physicalRoom:∀i (r:ℝ) (n:KNUnitDirection),|r|<width i→
    let x:=(r,n.val)
    let v:KNModelVelocity:=((clock i,-1),0)
    (∀j:Fin k,j≠i→P.actualMPBlowupPosition i r n.val≠P.center j) ∧
    0<P.mpSignedCollarDenominator i x∧
    P.mpActualSignedNativeMetric i 1 x v v<0∧
    P.mpActualSignedNativeMetric i 1 x v ((1,0),0)<0∧
    0<P.mpActualSignedRadialKernelCoefficient i 1 (clock i) x
  radialRate:∀i (r:ℝ) (n:Spatial) (v:KNModelVelocity),|r|<width i→
    P.mpSignedCollarDenominator i (r,n)≠0→
    0<v.1.1-clock i*v.1.2→P.mpActualSignedNativeMetric i 1 (r,n) v ((1,0),0)≤0→
    v.1.2≤(2/(P.mass i)^2)*|r| *(v.1.1-clock i*v.1.2)

theorem OriginalMPFiniteIngoingData.positiveSep (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) :
    ∀(i:Fin k) (r:ℝ),r∈Ioo (0:ℝ) (B.width i)→
      ∀n:KNUnitDirection,∀j:Fin k,j≠i→P.actualMPBlowupPosition i r n.val≠P.center j := by
  intro i r R n
  have h:|r|<B.width i:=by
    rw [abs_of_pos R.1]
    exact R.2
  exact (B.physicalRoom i r n h).1

theorem mp_actual_original_finite_family_has_one_same_ingress_data (P:MPCenters k) :
    Nonempty (OriginalMPFiniteIngoingData P) := by
  classical
  obtain ⟨a,a0,A⟩:=P.mp_actual_original_finite_centers_admit_one_separation_width
  choose C C0 r r0 H using fun i=>P.mp_actual_original_uniform_signed_radius_clock_observer_and_same_T i 1 (by norm_num)
  choose s s0 G using fun i=>P.mp_actual_ingoing_Killing_pairing_pays_uniform_true_radial_rate i (C i)
  let m:=min a 1
  let w:=fun i=>min m (min (r i) (s i))
  have m0:0<m:=lt_min a0 zero_lt_one
  have w0 (i:Fin k):0<w i:=lt_min m0 (lt_min (r0 i) (s0 i))
  have N:KNUnitDirection:=⟨![0,0,1],by norm_num [spatialDot,Fin.sum_univ_three]⟩
  refine ⟨⟨m,m0,min_le_right _ _,?_,w,C,w0,fun _=>min_le_left _ _,C0,N,?_,?_⟩⟩
  · intro i j D
    exact (mul_le_mul_of_nonneg_left (min_le_left a 1) (by norm_num)).trans_lt (A i j D)
  · intro i ρ n D
    exact H i ρ n (D.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  · intro i ρ n v D
    exact G i ρ n v (D.trans_le ((min_le_right _ _).trans (min_le_right _ _)))

def OriginalMPFiniteIngoingData.transitions (P:MPCenters k) (B:OriginalMPFiniteIngoingData P) :=
  P.mpActualFiniteIngoingTransitions B.width B.width_pos B.polarAnchor (B.positiveSep P)

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.OriginalMPFiniteIngoingData.positiveSep
#print axioms EMClassification.MPCenters.mp_actual_original_finite_family_has_one_same_ingress_data
