import integration_tod3.StationaryActualCanonicalResidualDerivative
import integration_tod3.StationaryActualAnyAngleContinuation

/-! Actual local Einstein equation for the two C30R rotated
fields. The homogeneous angle transport is proved on the same
physical chart and polynomial continuation reaches every
regular parameter, even across a zero of χ elsewhere. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter Set StationaryRicci Tod4
open scoped Topology ContDiff BigOperators Polynomial
noncomputable section

theorem actual_canonical_residual_zero_at_regular_angle
    (Ω : Set SpaceTimeModel) (g : Cov2) (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (P : ActualOriginalRotationChart Ω g E Φ F H) (W : CanonicalRotationPrimitive Ω (originalU E) H)
    (x : SpaceTimeModel) (hx : x∈Ω) (t : ℝ) (hχ : chiAngle (originalU E x) t≠0) :
    trueWrittenAngleResidual (registeredAngleMetric g (originalU E) W.angle)
      (fun θ=>registeredAngleFirst (originalU E) Φ F H W.angle θ x)
      (fun θ=>registeredAngleSecond (originalU E) H W.angle θ x) x t=0 := by
  let U := originalU E
  let w := W.angle
  let D := registeredAngleD U
  let Dp := registeredAngleDenPoly U
  let DP := Dp.polynomial x
  let p := registeredAngleMetric g U w
  let P₁ := fun u=>registeredAngleFirst U Φ F H w u
  let P₂ := fun u=>registeredAngleSecond U H w u
  let ζ := fun u=>actualAngleZetaField D w u x
  let R := trueWrittenAngleResidual p (fun u=>P₁ u x) (fun u=>P₂ u x) x
  let Q := registeredParamResidual g U Φ F H W.parameter x
  let A := fun u=>actualRankA stationTime (w u x) (D u x)
  let B := fun u=>actualRankB stationTime (w u x)
  let O := P.ernst.isOpen
  have wc (y : SpaceTimeModel) (hy : y∈Ω) := actual_canonical_primitive_reads Ω U H O W y hy
  have hUS := actual_originalU_smooth_on Ω E P.ernst.ernstSmooth
  have hU (y : SpaceTimeModel) (hy : y∈Ω) : ContDiffAt ℝ ∞ U y :=
    (hUS y hy).contDiffAt (O.mem_nhds hy)
  have dχ : chiAngle (U x) 0=1 := (actual_angle_zero_coefficients (U x) 0 0 0).1
  have Dread (u : ℝ) : DP.eval (Real.cos u)=D u x := by
    unfold DP
    rw [←actual_jetPoly_eval_polynomial,actual_registered_den_poly_eval]
    rfl
  have D0 : DP.eval (Real.cos 0)≠0 := by
    rw [Dread]
    change Complex.normSq (chiAngle (U x) 0)≠0
    rw [dχ,Complex.normSq_one]
    exact one_ne_zero
  have eχ : ∀ᶠ u in 𝓝 (0:ℝ),chiAngle (U x) u≠0 :=
    (actual_chiAngle_derivative (U x) 0).continuousAt.eventually
      (isOpen_compl_singleton.mem_nhds (show chiAngle (U x) 0≠0 by rw [dχ]; exact one_ne_zero))
  obtain ⟨ε,hε,localχ⟩ := Metric.eventually_nhds_iff.mp eχ
  have nz (u : ℝ) (hu : u∈Ioo (0-ε) (0+ε)) : chiAngle (U x) u≠0 := by
    apply localχ
    rw [Real.dist_eq,sub_zero,abs_lt]
    simpa only [zero_sub,zero_add,mem_Ioo] using hu
  have wt (u : ℝ) : (∑ i,stationTime i*w u x i)=1-D u x := by
    simpa [stationTime,ite_mul] using (wc x hx).1 u
  have BAt (u : ℝ) (hu : u∈Ioo (0-ε) (0+ε)) : B u*A u=1 :=
    actual_rank_left_inverse stationTime (w u x) (D u x)
      (Complex.normSq_pos.mpr (nz u hu)).ne' (wt u)
  have Bd (u : ℝ) (hu : u∈Ioo (0-ε) (0+ε)) :
      MatrixAngleDeriv B (-(rankTerm stationTime (ζ u)*B u)) u :=
    actual_rank_B_angleDerivative stationTime (fun u=>w u x) (fun u=>D u x) u
      (angleScalarDot D u x) (angleOneFormDot w u x)
      (Complex.normSq_pos.mpr (nz u hu)).ne'
      (actual_registered_normsq_angle_differentiable U u x).hasDerivAt
      (fun i=>((wc x hx).2.2.2.1 u i).hasDerivAt) (Filter.Eventually.of_forall wt)
  have Rd (u : ℝ) (hu : u∈Ioo (0-ε) (0+ε)) :
      MatrixAngleDeriv R (rankSymmetricReply (ζ u) (R u)) u :=
    actual_canonical_residual_derivative Ω g E Φ F H P W u x hx (nz u hu)
  have eΩ : ∀ᶠ y in 𝓝 x,y∈Ω := O.mem_nhds hx
  obtain ⟨J,hJ,hMet⟩ := P.ernst.frame x hx
  have root0 : R 0=0 :=
    actual_angle_zero_Einstein_residual g U Φ F H w x
      (eΩ.mono (fun y hy=>(wc y hy).2.1)) J 1 (Or.inl rfl)
      hJ hMet (isUnit_iff_ne_zero.mpr (P.gNeg x hx).ne) (P.Fskew x hx)
      (actual_writtenHodge_as_physicalPoint g F x (P.Fdual x hx).1) (P.Einstein x hx)
  have hQ := actualMatrix_inverse_coefficient_contDiffOn Ω g P.gSmooth
    (fun y hy=>(P.gNeg y hy).ne)
  have rat (i j : Ix) : OverPolynomial DP (fun s=>Q s i j) :=
    actual_registered_residual_param_rational g U Φ F H W.parameter Ω O hU
      (fun y hy=>(P.phiSmooth y hy).contDiffAt (O.mem_nhds hy))
      (fun i j y hy=>(P.FSmooth i j y hy).contDiffAt (O.mem_nhds hy))
      (fun i j y hy=>(P.ernst.Hsmooth i j y hy).contDiffAt (O.mem_nhds hy))
      P.gSmooth hQ (fun y hy=>isUnit_iff_ne_zero.mpr (P.gNeg y hy).ne)
      (wc x hx).2.2.2.2.2 W.normal x hx i j
  have read (u : ℝ) (hu : chiAngle (U x) u≠0) : Q (Real.cos u)=R u := by
    obtain ⟨neg,J',hJ',hMet'⟩ := actual_canonical_rotation_frame Ω g E Φ F H P W u x hx hu
    have metric := (actual_registered_angle_as_parameter g U Φ F H W.parameter u x).1
    have fields := actual_canonical_Maxwell_read_at Ω g E Φ F H P W u x hx hu
    have sk := actual_registered_angle_alternating U Φ F H w u x (P.Fskew x hx) (P.ernst.Hskew x hx)
    exact actual_registered_residual_as_angle g U Φ F H W.parameter u x hu J' hJ'
      (congrArg (fun r : Cov2=>r x) metric |>.trans hMet')
      (by rw [metric]; exact isUnit_iff_ne_zero.mpr neg.ne)
      sk.1 sk.2 (by rw [metric]; exact fields.1.2.2.1) (by rw [metric]; exact fields.2.2.2.1)
  have zero := actual_transform_residual_from_any_regular_angle A B R ζ 0 ε hε
    BAt Bd Rd root0 DP D0 Q rat (eχ.mono read)
  have Dt : DP.eval (Real.cos t)≠0 := by rw [Dread]; exact (Complex.normSq_pos.mpr hχ).ne'
  exact (read t hχ).symm.trans (zero (Real.cos t) Dt)

theorem actual_canonical_rotation_Einstein
    (Ω : Set SpaceTimeModel) (g : Cov2) (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (P : ActualOriginalRotationChart Ω g E Φ F H) (W : CanonicalRotationPrimitive Ω (originalU E) H)
    (t : ℝ) (x : SpaceTimeModel) (hx : x∈Ω) (hχ : chiAngle (originalU E x) t≠0) (i j : Ix) :
    let U := originalU E
    let p := registeredAngleMetric g U W.angle t
    let P₁ := registeredAngleFirst U Φ F H W.angle t
    let P₂ := registeredAngleSecond U H W.angle t
    ricci p x i j=2*(emStress p (readRealTwo P₁) x i j+emStress p (readRealTwo P₂) x i j) := by
  let U := originalU E
  let p := registeredAngleMetric g U W.angle t
  let P₁ := registeredAngleFirst U Φ F H W.angle t
  let P₂ := registeredAngleSecond U H W.angle t
  obtain ⟨neg,J,hJ,hMet⟩ := actual_canonical_rotation_frame Ω g E Φ F H P W t x hx hχ
  have z := congrArg (fun M : R4=>M i j)
    (actual_canonical_residual_zero_at_regular_angle Ω g E Φ F H P W x hx t hχ)
  change ricci p x i j-actualTwoFieldSource (p x)⁻¹ (P₁ x) (P₂ x) i j=0 at z
  have fields := actual_canonical_Maxwell_read_at Ω g E Φ F H P W t x hx hχ
  have sk := actual_registered_angle_alternating U Φ F H W.angle t x (P.Fskew x hx) (P.ernst.Hskew x hx)
  exact (sub_eq_zero.mp z).trans
    (actual_twoFieldSource_same_physical p P₁ P₂ x J hJ hMet (isUnit_iff_ne_zero.mpr neg.ne)
      sk.1 sk.2 fields.1.2.2.1 fields.2.2.2.1 i j)

#print axioms actual_canonical_residual_zero_at_regular_angle
#print axioms actual_canonical_rotation_Einstein
end
end EMClassification.Tod3.StationaryTransform

