import integration_tod3.RecoveryActualTrueProductFromSamePairedRotation
import integration_tod3.PhysicalMPInverse

/-! At C₀=d₀=0 the normalized charge is exactly one and the true
original scalar U is a positive real inverse. Consequently the phase
U/bar U is one, no field is divided by its amplitude, and the forward
rank pull of the same old two-form is precisely the registered second
field. Its real and imaginary matrices are both retained. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Tod4 StationaryTransform StationaryRicci SpinClifford PairedGeometry RestHarmonic KNConverse
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_recovery_positive_static_real_phase_and_transformation_scale_are_forced
    {p N β d₀ b:ℝ} (N0:0<N) (pp:0<p) (charge:0≤β)
    (root:d₀=0) (null:p^2-N^2=d₀^2) (zero:1-β^2-d₀^2=0)
    (azimuth:b^2≤1-β^2-d₀^2) (U:ℂ) (read:U=(1+p-b*Complex.I)⁻¹) :
    p=N ∧ β=1 ∧ b=0 ∧ U=(((1+N)⁻¹:ℝ):ℂ) ∧ U≠0 ∧ star U=U ∧
      Complex.normSq U=mpScale N := by
  have pn:p=N:=by nlinarith [root,null,sq_nonneg (p-N)]
  have be:β=1:=by nlinarith [root,zero,sq_nonneg (β-1)]
  have bz:b=0:=by nlinarith [azimuth,zero,sq_nonneg b]
  have v:U=(((1+N)⁻¹:ℝ):ℂ):=by rw [read,pn,bz];push_cast;ring
  have n1:0<1+N:=by linarith
  have u0:U≠0:=by rw [v];exact_mod_cast inv_ne_zero n1.ne'
  refine ⟨pn,be,bz,v,u0,?_,?_⟩
  · rw [v];exact Complex.conj_ofReal _
  · rw [v,Complex.normSq_ofReal]
    change (1+N)⁻¹*(1+N)⁻¹=((1+N)^2)⁻¹
    rw [←sq,inv_pow]

theorem actual_recovery_unit_static_branch_gives_the_forward_same_original_complex_Maxwell_tensor
    (U Φ:SpaceTimeModel→ℂ) (F H:SpaceTimeModel→Two) (w:ℝ→SpaceTimeModel→V4) (x:SpaceTimeModel)
    (hu:U x≠0) (real:star (U x)=U x) (phi:Φ x=U x) :
    let t:=Real.pi/2
    let D:=registeredAngleD U t x
    let A:=actualRankA stationTime (w t x) D
    let B:=registeredAngleSecond U H w t
    (∑i,stationTime i*w t x i)=1-D → registeredAngleFirst U Φ F H w t x=0 →
    realFrameComplexPull A (F x)=B x ∧
      A.transpose*readRealTwo F x*A=readRealTwo B x ∧
      A.transpose*readImagTwo F x*A=readImagTwo B x := by
  intro t D A B wt z1
  have p:Φ x=(1:ℂ)*U x:=by rwa [one_mul]
  have old:=actual_sZero_stationary_old_Maxwell_inverse U Φ F H w x 1 hu p wt z1
  let K:=actualRankB stationTime (w t x)
  have id:F x=realFrameComplexPull K (B x):=by
    change F x=scaleForm (1*(U x/star (U x))) (realFrameComplexPull K (B x)) at old
    rw [real,div_self hu,one_mul] at old
    exact old.trans (by funext i j;exact one_mul _)
  have d:D≠0:=by
    change Complex.normSq (chiAngle (U x) t)≠0
    rw [kn_sZero_actual_angle_uses_U];exact (Complex.normSq_pos.mpr hu).ne'
  have AB:K*A=1:=actual_rank_left_inverse _ _ _ d wt
  have f:realFrameComplexPull A (F x)=B x:=by rw [id];exact actual_complex_pull_inverse_composition K A AB (B x)
  refine ⟨f,?_,?_⟩
  · ext i j
    exact (actual_rank_complex_as_real_Pull A (F x) i j).symm.trans (congrArg (fun Z:Two=>(Z i j).re) f)
  · ext i j
    exact (actual_rank_complex_as_imag_Pull A (F x) i j).symm.trans (congrArg (fun Z:Two=>(Z i j).im) f)

#print axioms actual_recovery_positive_static_real_phase_and_transformation_scale_are_forced
#print axioms actual_recovery_unit_static_branch_gives_the_forward_same_original_complex_Maxwell_tensor
end
end EMClassification.Tod3.Recovery