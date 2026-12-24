import TOD2_REALIZATION_MP_ACTUAL_SIGNED_POTENTIAL_TRUE_PULL_R5

/-! The regular signed Faraday tensor in the original MP collar
is the direct pullback of the physical Cartesian field on the
positive side, with the exact cancellation of the clock shear. -/
namespace EMClassification.MPCenters
open Set Function
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {k:ℕ}
local notation "V" => KNConverse.KNModelVelocity

def mpActualSignedNativeFaraday (P:MPCenters k) (i:Fin k) (ε:ℝ) (x:ℝ×Spatial)
    (u v:V) : ℝ :=
  fderiv ℝ (P.mpSignedActualPotentialScalar i) x (u.1.2,u.2)*v.1.1-
    fderiv ℝ (P.mpSignedActualPotentialScalar i) x (v.1.2,v.2)*u.1.1-
    ε*(P.mpActualSignedWeightedAngular i x u.2*v.1.2-P.mpActualSignedWeightedAngular i x v.2*u.1.2)

theorem mp_actual_signed_full_potential_jet_splits_in_true_radial_and_angular_rows
    (P:MPCenters k) (i:Fin k) (r:ℝ) (n w:Spatial) (a:ℝ)
    (A:P.mpSignedCollarDenominator i (r,n)≠0)
    (S:∀j:Fin k,j≠i→P.actualMPBlowupPosition i r n≠P.center j) :
    fderiv ℝ (P.mpSignedActualPotentialScalar i) (r,n) (a,w)=
      a*fderiv ℝ (P.mpSignedActualPotentialScalar i) (r,n) (1,0)+
        P.mpActualSignedPotentialAngular i (r,n) w := by
  let f:=P.mpSignedActualPotentialScalar i
  let l:=fun t:ℝ=>(r,n+t • w)
  have h := P.actualMPRegularSignedFactor_contDiffAt i (r,n) S
  have B : ContDiffAt ℝ ∞ (P.mpSignedCollarDenominator i) (r,n) := by
    unfold mpSignedCollarDenominator mpCollarRegular
    exact (contDiffAt_const.add (contDiffAt_fst.mul contDiffAt_const)).add ((contDiffAt_fst.pow 2).mul h)
  have F : DifferentiableAt ℝ f (r,n) :=
    (contDiffAt_fst.div B A : ContDiffAt ℝ ∞ f (r,n)).differentiableAt (by simp)
  have L : HasDerivAt l (0,w) 0 :=
    (hasDerivAt_const (0:ℝ) r).prodMk (by simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add n)
  have D := F.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) L (by simp [l])
  have U := D.unique (P.actualMP_signed_potential_true_angular i r n w A (h.differentiableAt (by simp)))
  change fderiv ℝ f (r,n) (0,w)=_ at U
  change fderiv ℝ f (r,n) (a,w)=_
  rw [show ((a,w):ℝ×Spatial)=a • ((1,0):ℝ×Spatial)+(0,w) by simp,map_add,map_smul,smul_eq_mul,U]

theorem mp_actual_signed_Faraday_is_exact_same_original_exterior_pull
    (P:MPCenters k) (i:Fin k) (ε r:ℝ) (n:Spatial) (u v:V)
    (rp:0<r) (N:spatialDot n n=1) (Tu:spatialDot n u.2=0) (Tv:spatialDot n v.2=0)
    (S:∀j,P.actualMPBlowupPosition i r n≠P.center j)
    (A:P.mpSignedCollarDenominator i (r,n)≠0) :
    P.maxwell ⟨P.actualMPBlowupPosition i r n,S⟩
      (P.mpActualPhysicalSingularClockShiftVelocity i ε r n u)
      (P.mpActualPhysicalSingularClockShiftVelocity i ε r n v)=
    P.mpActualSignedNativeFaraday i ε (r,n) u v := by
  let y:P.Exterior:=⟨P.actualMPBlowupPosition i r n,S⟩
  let f:=fderiv ℝ (P.mpSignedActualPotentialScalar i) (r,n)
  let H₀:=P.mass i/r+P.actualMPRegularBase i
  have E (w:V) (W:spatialDot n w.2=0) :
      f (w.1.2,w.2)= -((P.H y)^2)⁻¹*P.dH y (w.1.2 • n+r • w.2) :=
    P.mp_actual_signed_potential_true_pull_on_normalized_sphere_germ i r n w.2 w.1.2 rp N W S A
  have B (w:V) : f (w.1.2,w.2)=w.1.2*f (1,0)+P.mpActualSignedPotentialAngular i (r,n) w.2 :=
    P.mp_actual_signed_full_potential_jet_splits_in_true_radial_and_angular_rows i r n w.2 w.1.2 A (fun j _=>S j)
  have C (w:V) : P.mpActualSignedWeightedAngular i (r,n) w.2=
      H₀^2*P.mpActualSignedPotentialAngular i (r,n) w.2 :=
    (P.actualMP_true_weighted_angular_cross_matches_exterior i r n w.2 rp).symm
  have hPow : (P.H y)^(-2:ℤ)=((P.H y)^2)⁻¹ := by simp
  unfold maxwell mpActualPhysicalSingularClockShiftVelocity mpActualSignedNativeFaraday
  change -(P.H y)^(-2:ℤ)*(P.dH y (u.1.2 • n+r • u.2)*(v.1.1-ε*H₀^2*v.1.2)-
      P.dH y (v.1.2 • n+r • v.2)*(u.1.1-ε*H₀^2*u.1.2))=
    f (u.1.2,u.2)*v.1.1-f (v.1.2,v.2)*u.1.1-
      ε*(P.mpActualSignedWeightedAngular i (r,n) u.2*v.1.2-
         P.mpActualSignedWeightedAngular i (r,n) v.2*u.1.2)
  rw [hPow]
  calc
    _=f (u.1.2,u.2)*(v.1.1-ε*H₀^2*v.1.2)-
       f (v.1.2,v.2)*(u.1.1-ε*H₀^2*u.1.2) := by rw [E u Tu,E v Tv];ring
    _=_ := by rw [B u,B v,C u,C v];ring

theorem mp_actual_original_signed_Faraday_root_is_native_electric_two_plane
    (P:MPCenters k) (i:Fin k) (ε:ℝ) (n:Spatial) (u v:V) :
    P.mpActualSignedNativeFaraday i ε (0,n) u v =
      fderiv ℝ (P.mpSignedActualPotentialScalar i) (0,n) (1,0)*
        (u.1.2*v.1.1-v.1.2*u.1.1) := by
  have A : P.mpSignedCollarDenominator i (0,n)≠0 := by
    simpa [mpSignedCollarDenominator,mpCollarRegular] using (P.mass_pos i).ne'
  have no (j:Fin k) (J:j≠i) : P.actualMPBlowupPosition i 0 n≠P.center j := by
    unfold actualMPBlowupPosition
    simp only [zero_smul,add_zero]
    exact fun C=>J (P.distinct C).symm
  have A0 (w:Spatial) : P.mpActualSignedPotentialAngular i (0,n) w=0 := by
    simp [mpActualSignedPotentialAngular]
  unfold mpActualSignedNativeFaraday
  rw [P.mp_actual_signed_full_potential_jet_splits_in_true_radial_and_angular_rows i 0 n u.2 u.1.2 A no,
    P.mp_actual_signed_full_potential_jet_splits_in_true_radial_and_angular_rows i 0 n v.2 v.1.2 A no,
    P.actualMP_weighted_angular_cross_vanishes_at_signed_root,
    P.actualMP_weighted_angular_cross_vanishes_at_signed_root,A0,A0]
  ring

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_signed_full_potential_jet_splits_in_true_radial_and_angular_rows
#print axioms EMClassification.MPCenters.mp_actual_signed_Faraday_is_exact_same_original_exterior_pull
#print axioms EMClassification.MPCenters.mp_actual_original_signed_Faraday_root_is_native_electric_two_plane
