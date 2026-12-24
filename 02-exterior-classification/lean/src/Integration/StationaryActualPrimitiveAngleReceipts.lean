import integration_tod3.StationaryActualAngularSourceIdentification
import integration_tod3.StationaryPhysicalThetaReality

/-! The actual normalized primitive supplies both contractions
used for the angular Maxwell source. The exterior read dw=Θ
also gives the exact 2D Re G slot, with a common real D. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter Set StationaryRicci
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actual_timeContract_of_real_stationary_exterior
    (W : SpaceTimeModel→V4) (D : SpaceTimeModel→ℝ)
    (x : SpaceTimeModel) (κ : ℝ)
    (hD : DifferentiableAt ℝ D x) (hw : ∀ i,DifferentiableAt ℝ (fun y=>W y i) x)
    (stat : ∀ i,chartOnePartial W x 0 i=0)
    (norm : (fun y=>W y 0)=ᶠ[𝓝 x] (fun y=>κ-D y)) :
    iTwo (realToComplexSlot stationTime)
      (dOne (dChartOne (fun y=>realToComplexSlot (W y)) x))=
      chartPotentialOne (fun y=>(D y:ℂ)) x := by
  funext i
  have E : (fun y=>W y 0)=ᶠ[𝓝 x] (fun y=> -(D y-κ)) :=
    norm.mono (fun _ h=>h.trans (by ring))
  have hr := actual_normalized_stationary_zeta_contract W (fun y=>D y-κ) x stat E i
  have hh : chartPartial (fun y=>D y-κ) x i=chartPartial D x i := by
    have hc : DifferentiableAt ℝ (fun _ : SpaceTimeModel=>κ) x := differentiableAt_const _
    rw [actual_partial_sub D (fun _=>κ) x i hD hc]
    simp [chartPartial]
  have hz : dOne (dChartOne (fun y=>realToComplexSlot (W y)) x) 0 i=
      chartPotentialOne (fun y=>(D y:ℂ)) x i := by
    rw [actual_realEmb_exterior W x hw 0 i]
    change (writtenZetaExterior W x 0 i:ℂ)=dSlot (fun y=>(D y:ℂ)) x i
    rw [hr,hh,actual_realEmb_chartPartial D x i hD]
  calc
    _ = dOne (dChartOne (fun y=>realToComplexSlot (W y)) x) 0 i := by
      simp [iTwo,realToComplexSlot,stationTime,Fin.sum_univ_succ]
    _ = _ := hz

theorem actual_theta_conjugate_pair_is_rotated_G
    (U H : ℂ) (t : ℝ) (hχ : chiAngle U t≠0) :
    let χ := chiAngle U t
    let D := Complex.normSq χ
    star χ*cAngle H t+χ*star (cAngle H t)=((2*D*(gAngle U H t).re : ℝ):ℂ) := by
  let χ := chiAngle U t
  let C := cAngle H t
  let Z := star χ*C
  have e : gAngle U H t=C/χ := by
    unfold gAngle rotatedG C cAngle χ chiAngle
    rw [div_div]
  have he : (Complex.normSq χ:ℂ)*(C/χ)=Z := by
    rw [actual_normSq_real_denominator,mul_assoc,mul_comm χ (C/χ),div_mul_cancel₀ C hχ]
  change Z+χ*star C=_
  have hz : χ*star C=star Z := by unfold Z; simp only [star_mul,star_star,mul_comm]
  rw [hz,e]
  have r := congrArg Complex.re he
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at r
  rw [mul_assoc,r]
  apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,two_mul]

theorem actual_primitive_angle_dw_formula
    (U : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two)
    (w : ℝ→SpaceTimeModel→V4) (θ : ℝ) (x : SpaceTimeModel)
    (hw : ∀ i,DifferentiableAt ℝ (fun y=>w θ y i) x)
    (hχ : chiAngle (U x) θ≠0)
    (primitive : dOne (dChartOne (fun u=>realToComplexSlot (w θ u)) x)=
      thetaForm (fun u=>chiAngle (U u) θ) (fun u=>star (chiAngle (U u) θ))
        (fun u a b=>cAngle (H u a b) θ)
        (fun u a b=>star (cAngle (H u a b) θ)) x) (i j : Ix) :
    realExteriorChart (w θ) x i j=
      2*Complex.normSq (chiAngle (U x) θ)*(gAngle (U x) (H x i j) θ).re := by
  have h := congrArg (fun P : Two=>P i j) primitive
  change dOne (dChartOne (fun y=>realToComplexSlot (w θ y)) x) i j=
    star (chiAngle (U x) θ)*cAngle (H x i j) θ+
      chiAngle (U x) θ*star (cAngle (H x i j) θ) at h
  rw [actual_realEmb_exterior (w θ) x hw i j,actual_theta_conjugate_pair_is_rotated_G (U x) (H x i j) θ hχ] at h
  exact Complex.ofReal_injective h

#print axioms actual_timeContract_of_real_stationary_exterior
#print axioms actual_theta_conjugate_pair_is_rotated_G
#print axioms actual_primitive_angle_dw_formula
end
end EMClassification.Tod3.StationaryTransform

