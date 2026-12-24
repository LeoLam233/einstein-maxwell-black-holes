import TOD2_REALIZATION_MP_SIGNED_SMOOTH_COLLAR_R2
import TOD2_REALIZATION_MP_COLLAR_RADIAL
import TOD2_REALIZATION_MP_ROOT_BLOCK_R3

/-! C30R §9 genuine MP radial/time/angle block. The exterior
equalities use the actual harmonic coefficient H of the finite
centre model. The written coefficients are regular through the
signed radius, not a separate putative horizon metric. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Topology
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1900000
namespace MPCenters
variable {k : ℕ}

def mpSignedCollarDenominator (P : MPCenters k) (i : Fin k) (x : ℝ×Spatial) : ℝ :=
  mpCollarRegular (P.mass i) (P.actualMPRegularBase i) x.1 (P.actualMPRegularSignedFactor i x.1 x.2)

def mpSignedCollarLeading (P : MPCenters k) (i : Fin k) (x : ℝ×Spatial) : ℝ :=
  mpCollarLeading (P.mass i) (P.actualMPRegularBase i) x.1

def mpSignedCollarMetricTime (P : MPCenters k) (i : Fin k) (x : ℝ×Spatial) : ℝ :=
  -(x.1/P.mpSignedCollarDenominator i x)^2

def mpSignedCollarMetricCross (P : MPCenters k) (i : Fin k) (ε : ℝ) (x : ℝ×Spatial) : ℝ :=
  ε*(P.mpSignedCollarLeading i x/P.mpSignedCollarDenominator i x)^2

def mpSignedCollarMetricRadial (P : MPCenters k) (i : Fin k) (x : ℝ×Spatial) : ℝ :=
  mpCollarRadialCoefficient (P.mass i) (P.actualMPRegularBase i) x.1 (P.actualMPRegularSignedFactor i x.1 x.2)

def mpSignedCollarMetricAngular (P : MPCenters k) (i : Fin k) (x : ℝ×Spatial) : ℝ :=
  (P.mpSignedCollarDenominator i x)^2

theorem mpSignedCollar_four_metric_coefficients_read_true
    (P : MPCenters k) (i : Fin k) (ε r : ℝ) (n : Spatial) (hr : 0<r)
    (u : spatialDot n n=1)
    (sep : ∀j,P.actualMPBlowupPosition i r n≠P.center j)
    (regular : P.mpSignedCollarDenominator i (r,n)≠0) :
    let H := P.H ⟨P.actualMPBlowupPosition i r n,sep⟩
    let H₀ := P.mass i/r+P.actualMPRegularBase i
    (-(H⁻¹)^2)=P.mpSignedCollarMetricTime i (r,n) ∧
    ε*(H₀/H)^2=P.mpSignedCollarMetricCross i ε (r,n) ∧
    H^2-H₀^4/H^2=P.mpSignedCollarMetricRadial i (r,n) ∧
    (r*H)^2=P.mpSignedCollarMetricAngular i (r,n) := by
  intro H H₀
  let A := P.mpSignedCollarDenominator i (r,n)
  let B := P.mpSignedCollarLeading i (r,n)
  let h := P.actualMPRegularSignedFactor i r n
  have decom : H=H₀+r*h := P.actualMP_harmonic_factor_exact_blowup i r n hr u sep
  have ha : H=A/r := by
    rw [decom]
    dsimp only [H₀,A,mpSignedCollarDenominator,mpCollarRegular,h]
    field_simp [hr.ne']
  have hb : H₀=B/r := by
    dsimp only [H₀,B,mpSignedCollarLeading,mpCollarLeading]
    field_simp [hr.ne']
  constructor
  · change -(H⁻¹)^2= -(r/A)^2
    rw [ha,inv_div]
  constructor
  · change ε*(H₀/H)^2=ε*(B/A)^2
    rw [ha,hb]
    congr 2
    field_simp [hr.ne',regular]
  constructor
  · rw [decom]
    exact mpCollarRadialCoefficient_read (P.mass i) (P.actualMPRegularBase i) r h hr.ne' regular
  · change (r*H)^2=A^2
    rw [ha]
    congr 1
    field_simp [hr.ne']

theorem mpSignedCollar_real_horizon_coefficients
    (P : MPCenters k) (i : Fin k) (ε : ℝ) (n : Spatial) (hm : P.mass i≠0) :
    P.mpSignedCollarMetricTime i (0,n)=0 ∧
    P.mpSignedCollarMetricCross i ε (0,n)=ε ∧
    P.mpSignedCollarMetricRadial i (0,n)=4*P.mass i*P.actualMPRegularSignedFactor i 0 n ∧
    P.mpSignedCollarMetricAngular i (0,n)=(P.mass i)^2 := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [mpSignedCollarMetricTime]
  · simp [mpSignedCollarMetricCross,mpSignedCollarDenominator,mpSignedCollarLeading,
      mpCollarRegular,mpCollarLeading,hm]
  · exact mpCollarRadialCoefficient_zero _ _ _ hm
  · simp [mpSignedCollarMetricAngular,mpSignedCollarDenominator,mpCollarRegular]

theorem mpSignedCollar_four_coefficients_CTop
    (P : MPCenters k) (i : Fin k) (ε : ℝ) (n : Spatial) (hm : P.mass i≠0) :
    ContDiffAt ℝ ∞ (P.mpSignedCollarMetricTime i) (0,n) ∧
    ContDiffAt ℝ ∞ (P.mpSignedCollarMetricCross i ε) (0,n) ∧
    ContDiffAt ℝ ∞ (P.mpSignedCollarMetricRadial i) (0,n) ∧
    ContDiffAt ℝ ∞ (P.mpSignedCollarMetricAngular i) (0,n) := by
  have h := P.actualMPRegularSignedFactor_at_horizon_smooth i n
  have A : ContDiffAt ℝ ∞ (P.mpSignedCollarDenominator i) (0,n) := by
    unfold mpSignedCollarDenominator mpCollarRegular
    exact (contDiffAt_const.add (contDiffAt_fst.mul contDiffAt_const)).add
      ((contDiffAt_fst.pow 2).mul h)
  have B : ContDiffAt ℝ ∞ (P.mpSignedCollarLeading i) (0,n) := by
    unfold mpSignedCollarLeading mpCollarLeading
    exact contDiffAt_const.add (contDiffAt_fst.mul contDiffAt_const)
  have a : P.mpSignedCollarDenominator i (0,n)≠0 := by
    simpa [mpSignedCollarDenominator,mpCollarRegular] using hm
  exact ⟨((contDiffAt_fst.div A a).pow 2).neg,
    contDiffAt_const.mul ((B.div A a).pow 2),
    mpCollarRadialCoefficient_contDiffAt _ _ contDiffAt_fst h rfl hm,A.pow 2⟩

end MPCenters
end
end EMClassification
#print axioms EMClassification.MPCenters.mpSignedCollar_four_metric_coefficients_read_true
#print axioms EMClassification.MPCenters.mpSignedCollar_real_horizon_coefficients
#print axioms EMClassification.MPCenters.mpSignedCollar_four_coefficients_CTop

