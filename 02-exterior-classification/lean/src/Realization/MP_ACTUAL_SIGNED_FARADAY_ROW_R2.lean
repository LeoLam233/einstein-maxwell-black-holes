import TOD2_REALIZATION_MP_ACTUAL_ANALYTIC_METRIC
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The actual angular Faraday row is r³ times a regular
signed function. Multiplication by H₀² costs precisely two
powers: the radial-angular coefficient is r times a
regular signed function at the same named root. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4470

namespace MPCenters
variable {k : ℕ}

def mpActualRegularAngularJet (P : MPCenters k) (i : Fin k)
    (x : ℝ×Spatial) (v : Spatial) : ℝ :=
  fderiv ℝ (fun w:ℝ×Spatial=>P.actualMPRegularSignedFactor i w.1 w.2) x (0,v)

def mpActualSignedPotentialAngular (P : MPCenters k) (i : Fin k)
    (x : ℝ×Spatial) (v : Spatial) : ℝ :=
  -x.1^3*P.mpActualRegularAngularJet i x v/(P.mpSignedCollarDenominator i x)^2

def mpActualSignedWeightedAngular (P : MPCenters k) (i : Fin k)
    (x : ℝ×Spatial) (v : Spatial) : ℝ :=
  -x.1*(P.mpSignedCollarLeading i x)^2*P.mpActualRegularAngularJet i x v/
    (P.mpSignedCollarDenominator i x)^2

theorem actualMP_signed_potential_true_angular
    (P : MPCenters k) (i : Fin k) (r : ℝ) (n u : Spatial)
    (nz : P.mpSignedCollarDenominator i (r,n)≠0)
    (reg : DifferentiableAt ℝ
      (fun w:ℝ×Spatial=>P.actualMPRegularSignedFactor i w.1 w.2) (r,n)) :
    HasDerivAt (fun t:ℝ=>P.mpSignedActualPotentialScalar i (r,n+t • u))
      (P.mpActualSignedPotentialAngular i (r,n) u) 0 := by
  let L := fun t:ℝ=>(r,n+t • u)
  let A := fun w:ℝ×Spatial=>P.actualMPRegularSignedFactor i w.1 w.2
  have z : L 0=(r,n) := by simp [L]
  have γ : HasDerivAt L (0,u) 0 := by
    let S : ℝ→L[ℝ](ℝ×Spatial) := ContinuousLinearMap.toSpanSingleton ℝ (0,u)
    have id : L=(fun t:ℝ=>(r,n)+S t) := by funext t; simp [L,S]
    have a : HasFDerivAt L S 0 := id.symm ▸ (S.hasFDerivAt (x:=(0:ℝ))).const_add (r,n)
    simpa [S] using a.hasDerivAt
  have hr : DifferentiableAt ℝ A (L 0) := z.symm ▸ reg
  have da : HasDerivAt (fun t:ℝ=>A (L t)) (P.mpActualRegularAngularJet i (r,n) u) 0 := by
    change HasDerivAt (A ∘ L) _ 0
    simpa only [z,mpActualRegularAngularJet,A] using hr.hasFDerivAt.comp_hasDerivAt 0 γ
  have Den : HasDerivAt (fun t:ℝ=>P.mpSignedCollarDenominator i (L t))
      (r^2*P.mpActualRegularAngularJet i (r,n) u) 0 := by
    have equal : (fun t:ℝ=>P.mpSignedCollarDenominator i (L t))=
        (fun t:ℝ=>(P.mass i + r*P.actualMPRegularBase i)+r^2*A (L t)) := by
      funext t
      rfl
    rw [equal]
    exact (da.const_mul (r^2)).const_add _
  have at0 : P.mpSignedCollarDenominator i (L 0)≠0 := by rw [z];exact nz
  have Q := (hasDerivAt_const (0:ℝ) r).div Den at0
  apply Q.congr_deriv
  rw [z]
  unfold mpActualSignedPotentialAngular
  simp only [zero_mul,zero_sub]
  ring

theorem actualMP_true_weighted_angular_cross_matches_exterior
    (P : MPCenters k) (i : Fin k) (r : ℝ) (n u : Spatial) (rp : 0<r) :
    (P.mass i/r+P.actualMPRegularBase i)^2*P.mpActualSignedPotentialAngular i (r,n) u=
      P.mpActualSignedWeightedAngular i (r,n) u := by
  unfold mpActualSignedPotentialAngular mpActualSignedWeightedAngular
  rw [show P.mass i/r+P.actualMPRegularBase i=P.mpSignedCollarLeading i (r,n)/r by
    unfold mpSignedCollarLeading mpCollarLeading
    field_simp [rp.ne']]
  field_simp [rp.ne']

theorem actualMP_weighted_angular_cross_vanishes_at_signed_root
    (P : MPCenters k) (i : Fin k) (n u : Spatial) :
    P.mpActualSignedWeightedAngular i (0,n) u=0 := by
  simp [mpActualSignedWeightedAngular]

end MPCenters
end
end EMClassification
#print axioms EMClassification.MPCenters.actualMP_signed_potential_true_angular
#print axioms EMClassification.MPCenters.actualMP_true_weighted_angular_cross_matches_exterior
#print axioms EMClassification.MPCenters.actualMP_weighted_angular_cross_vanishes_at_signed_root
