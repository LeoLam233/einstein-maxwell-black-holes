import integration_tod3.StationaryActualNormalizedAngleChart
import integration_tod3.StationaryActualAngleOperands

/-! The precise same-field source B=dζ=2 Re ℱ₂′ for the
stationary angular Ricci theorem. All angular derivatives use
the true primitive w and the true reference G, at the actual
coordinate metric and rank pull. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter
open StationaryRicci
open scoped Topology BigOperators ContDiff
noncomputable section

def angleWrittenSecondPhysical (U : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two)
    (D : ℝ→SpaceTimeModel→ℝ) (w : ℝ→SpaceTimeModel→V4) (θ : ℝ) (x : SpaceTimeModel) : Two :=
  rankScaledField (fun y=>star (chiAngle (U y) θ)) (fun _=>stationTime) (w θ) (D θ)
      (fun y=>writtenAngleZSecond (U y) (H y) θ) x

theorem actual_rank_real_of_scalar_re
    (A : R4) (R P : Two) (q : ℝ) (read : ∀ i j,(R i j).re=q*(P i j).re) (i j : Ix) :
    (pullActualTwo (fun a b=>(A a b:ℂ)) R i j).re=
      q*(pullActualTwo (fun a b=>(A a b:ℂ)) P i j).re := by
  rw [actual_rank_complex_as_real_Pull,actual_rank_complex_as_real_Pull]
  have he : Matrix.of (fun a b=>(R a b).re)=q • Matrix.of (fun a b=>(P a b).re) := by
    ext i j
    exact read i j
  rw [he,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]

theorem actual_same_dzeta_second_physical_source
    (U : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two)
    (D : ℝ→SpaceTimeModel→ℝ) (w : ℝ→SpaceTimeModel→V4)
    (θ : ℝ) (x : SpaceTimeModel) (i j : Ix)
    (hD0 : D θ x≠0) (hχ : chiAngle (U x) θ≠0)
    (hDread : (D θ x:ℂ)=star (chiAngle (U x) θ)*chiAngle (U x) θ)
    (hDangle : DifferentiableAt ℝ (fun t=>D t x) θ)
    (hWann : ∀ a,ContDiffAt ℝ 2 (fun p : ℝ×SpaceTimeModel=>w p.1 p.2 a) (θ,x))
    (hw : ∀ a,DifferentiableAt ℝ (fun u=>w θ u a) x)
    (hwDot : ∀ a,DifferentiableAt ℝ (fun u=>angleOneFormDot w θ u a) x)
    (hDspace : DifferentiableAt ℝ (D θ) x)
    (hσ : DifferentiableAt ℝ (actualAngleSigma D θ) x)
    (hDnear : ∀ᶠ y in 𝓝 x,D θ y≠0)
    (hWread : ∀ a b,∀ᶠ t in 𝓝 θ,
      realExteriorChart (w t) x a b=2*D t x*(gAngle (U x) (H x a b) t).re)
    (hDw : iTwo (realToComplexSlot stationTime)
      (dOne (dChartOne (fun y=>realToComplexSlot (w θ y)) x))=
      chartPotentialOne (fun y=>(D θ y:ℂ)) x)
    (hDwdot : iTwo (realToComplexSlot stationTime)
      (dOne (dChartOne (fun y=>realToComplexSlot (angleOneFormDot w θ y)) x))=
      chartPotentialOne (fun y=>(angleScalarDot D θ y:ℂ)) x) :
    writtenZetaExterior (actualAngleZetaField D w θ) x i j=
      2*(angleWrittenSecondPhysical U H D w θ x i j).re := by
  let T := realToComplexSlot stationTime
  let W : SpaceTimeModel→One := fun y=>realToComplexSlot (w θ y)
  let Wdot : SpaceTimeModel→One := fun y=>realToComplexSlot (angleOneFormDot w θ y)
  let σ := actualAngleSigma D θ
  let χ := chiAngle (U x) θ
  let Wc := writtenAngleZSecond (U x) (H x) θ
  let Q := dOne (dChartOne W x)
  let Qdot := dOne (dChartOne Wdot x)
  let Ω : Two := fun a b=>Qdot a b-(σ x:ℂ)*Q a b
  let A := actualRankA stationTime (w θ x) (D θ x)
  let P := scaleForm (star χ) Wc
  have ratio : (fun y=>(angleScalarDot D θ y:ℂ))=ᶠ[𝓝 x] (fun y=>(σ y:ℂ)*(D θ y:ℂ)) := by
    filter_upwards [hDnear] with y hy
    rw [←Complex.ofReal_mul]
    unfold σ actualAngleSigma
    rw [div_mul_cancel₀ _ hy]
  have con (b : Ix) : iTwo T Ω b=(D θ x:ℂ)*chartPotentialOne (fun y=>(σ y:ℂ)) x b :=
    actual_angular_theta_normalized_contraction (fun y=>(D θ y:ℂ)) (fun y=>(angleScalarDot D θ y:ℂ))
      (fun y=>(σ y:ℂ)) Q Qdot T x (Complex.ofRealCLM.differentiableAt.comp x hDspace)
      (Complex.ofRealCLM.differentiableAt.comp x hσ) ratio hDw hDwdot b
  have sk : skew Ω := by intro a b; unfold Ω Q Qdot dOne; ring
  have ew (a : Ix) : DifferentiableAt ℝ (fun y=>W y a) x :=
    Complex.ofRealCLM.differentiableAt.comp x (hw a)
  have ewd (a : Ix) : DifferentiableAt ℝ (fun y=>Wdot y a) x :=
    Complex.ofRealCLM.differentiableAt.comp x (hwDot a)
  have dif := actual_zeta_pull_of_real_angular_source (fun y=>(σ y:ℂ)) W Wdot T x (D θ x:ℂ) Ω
    (Complex.ofReal_ne_zero.mpr hD0) sk (Complex.ofRealCLM.differentiableAt.comp x hσ)
    ew ewd (fun _ _=>rfl) con i j
  have eZ : zetaChart (fun y=>(σ y:ℂ)) W Wdot=(fun y=>realToComplexSlot (actualAngleZetaField D w θ y)) := by
    funext y a
    unfold zetaChart W Wdot realToComplexSlot actualAngleZetaField actualZeta σ actualAngleSigma
    rw [Complex.ofReal_sub,Complex.ofReal_mul]
  have hZ (a : Ix) : DifferentiableAt ℝ (fun y=>actualAngleZetaField D w θ y a) x :=
    (hwDot a).sub (hσ.mul (hw a))
  have eA : rankAxis T (W x) (D θ x:ℂ)=(fun a b=>(A a b:ℂ)) := by
    funext a b
    exact (actual_rank_complex_columns stationTime (w θ x) (D θ x) a b).symm
  rw [eZ,eA,actual_realEmb_exterior _ x hZ] at dif
  have readΩ (a b : Ix) : (Ω a b).re=2*(P a b).re := by
    unfold Ω Q Qdot W Wdot
    rw [actual_realEmb_exterior _ x hw a b,actual_realEmb_exterior _ x hwDot a b]
    rw [←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.ofReal_re]
    have h := actual_angle_exterior_source_before_pull w (fun t=>D t x)
      (fun t a b=>gAngle (U x) (H x a b) t) θ (angleScalarDot D θ x) x a b
      (Wc a b/χ) hWann hD0 hDangle.hasDerivAt
      (actual_angle_dotG_same_form (U x) (H x a b) θ hχ) (hWread a b)
    change realExteriorChart (angleOneFormDot w θ) x a b-
      σ x*realExteriorChart (w θ) x a b=2*D θ x*(Wc a b/χ).re at h
    rw [h]
    exact actual_second_field_phase_identity χ (star χ) (Wc a b) (D θ x) hχ hDread
  have er : (pullActualTwo (fun a b=>(A a b:ℂ)) P i j)=angleWrittenSecondPhysical U H D w θ x i j := by
    unfold angleWrittenSecondPhysical rankScaledField rankUnscaledField P scaleForm
    simp only [pullActualTwo, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    ring
  have E := congrArg Complex.re dif
  change writtenZetaExterior (actualAngleZetaField D w θ) x i j=
    (pullActualTwo (fun a b=>(A a b:ℂ)) Ω i j).re at E
  rw [E,actual_rank_real_of_scalar_re A Ω P 2 readΩ i j,er]

#print axioms actual_rank_real_of_scalar_re
#print axioms actual_same_dzeta_second_physical_source
end
end EMClassification.Tod3.StationaryTransform

