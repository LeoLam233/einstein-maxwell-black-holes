import integration_tod3.StationaryActualOffShellResidual
import integration_tod3.StationaryActualAnyAngleContinuation

/-! Exact off-shell zero propagation based at any regular angle,
and the original physical Ricci residual at angle zero. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter Set StationaryRicci Tod4
open scoped Topology ContDiff BigOperators Polynomial
noncomputable section

theorem actual_off_shell_residual_zero_from_any_regular_angle
    (Ω : Set SpaceTimeModel) (g : Cov2) (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (P : ActualOffShellRotationChart Ω g E Φ F H) (W : CanonicalRotationPrimitive Ω (originalU E) H)
    (x : SpaceTimeModel) (hx : x∈Ω) (a t : ℝ)
    (ha : chiAngle (originalU E x) a≠0) (hχ : chiAngle (originalU E x) t≠0)
    (initial : trueWrittenAngleResidual (registeredAngleMetric g (originalU E) W.angle)
      (fun θ=>registeredAngleFirst (originalU E) Φ F H W.angle θ x)
      (fun θ=>registeredAngleSecond (originalU E) H W.angle θ x) x a=0) :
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
  have Dread (u : ℝ) : DP.eval (Real.cos u)=D u x := by
    unfold DP
    rw [←actual_jetPoly_eval_polynomial,actual_registered_den_poly_eval]
    rfl
  have D0 : DP.eval (Real.cos a)≠0 := by
    rw [Dread]
    exact (Complex.normSq_pos.mpr ha).ne'
  have eχ : ∀ᶠ u in 𝓝 a,chiAngle (U x) u≠0 :=
    (actual_chiAngle_derivative (U x) a).continuousAt.eventually
      (isOpen_compl_singleton.mem_nhds ha)
  obtain ⟨ε,hε,localχ⟩ := Metric.eventually_nhds_iff.mp eχ
  have nz (u : ℝ) (hu : u∈Ioo (a-ε) (a+ε)) : chiAngle (U x) u≠0 := by
    apply localχ
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  have wt (u : ℝ) : (∑ i,stationTime i*w u x i)=1-D u x := by
    simpa [stationTime,ite_mul] using (wc x hx).1 u
  have BAt (u : ℝ) (hu : u∈Ioo (a-ε) (a+ε)) : B u*A u=1 :=
    actual_rank_left_inverse stationTime (w u x) (D u x)
      (Complex.normSq_pos.mpr (nz u hu)).ne' (wt u)
  have Bd (u : ℝ) (hu : u∈Ioo (a-ε) (a+ε)) :
      MatrixAngleDeriv B (-(rankTerm stationTime (ζ u)*B u)) u :=
    actual_rank_B_angleDerivative stationTime (fun u=>w u x) (fun u=>D u x) u
      (angleScalarDot D u x) (angleOneFormDot w u x)
      (Complex.normSq_pos.mpr (nz u hu)).ne'
      (actual_registered_normsq_angle_differentiable U u x).hasDerivAt
      (fun i=>((wc x hx).2.2.2.1 u i).hasDerivAt) (Filter.Eventually.of_forall wt)
  have Rd (u : ℝ) (hu : u∈Ioo (a-ε) (a+ε)) :
      MatrixAngleDeriv R (rankSymmetricReply (ζ u) (R u)) u :=
    actual_off_shell_canonical_residual_derivative Ω g E Φ F H P W u x hx (nz u hu)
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
    obtain ⟨neg,J',hJ',hMet'⟩ := actual_off_shell_canonical_rotation_frame Ω g E Φ F H P W u x hx hu
    have metric := (actual_registered_angle_as_parameter g U Φ F H W.parameter u x).1
    have fields := actual_off_shell_canonical_Maxwell_read_at Ω g E Φ F H P W u x hx hu
    have sk := actual_registered_angle_alternating U Φ F H w u x (P.Fskew x hx) (P.ernst.Hskew x hx)
    exact actual_registered_residual_as_angle g U Φ F H W.parameter u x hu J' hJ'
      (congrArg (fun r : Cov2=>r x) metric |>.trans hMet')
      (by rw [metric]; exact isUnit_iff_ne_zero.mpr neg.ne)
      sk.1 sk.2 (by rw [metric]; exact fields.1.2.2.1) (by rw [metric]; exact fields.2.2.2.1)
  have zero := actual_transform_residual_from_any_regular_angle A B R ζ a ε hε
    BAt Bd Rd initial DP D0 Q rat (eχ.mono read)
  have Dt : DP.eval (Real.cos t)≠0 := by rw [Dread]; exact (Complex.normSq_pos.mpr hχ).ne'
  exact (read t hχ).symm.trans (zero (Real.cos t) Dt)

theorem actual_off_shell_angle_zero_reads_original
    (g₀ : Cov2) (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (w : ℝ→SpaceTimeModel→V4) (x : SpaceTimeModel) (w0 : ∀ᶠ y in 𝓝 x,w 0 y=0)
    (J : R4) (s : ℝ) (hs : s=1 ∨ s= -1)
    (hJ : IsUnit J.det) (hMet : g₀ x=J.transpose*ηLorentzFour*J) (hg : IsUnit (g₀ x).det)
    (hFs : skew (F x))
    (hFd : physicalPointDual (g₀ x) (complexReMatrix (F x)) s=complexImMatrix (F x))
    :
    trueWrittenAngleResidual (registeredAngleMetric g₀ U w)
      (fun t=>registeredAngleFirst U Φ F H w t x) (fun t=>registeredAngleSecond U H w t x) x 0=
      Matrix.of (fun i j=>ricci g₀ x i j-2*emStress g₀ (readRealTwo F) x i j) := by
  have hMetric : registeredAngleMetric g₀ U w 0=ᶠ[𝓝 x] g₀ := w0.mono
    (fun y hy=>(actual_angle_zero_rankMetric g₀ U w y hy).2.2)
  have hQ := hMetric.self_of_nhds
  obtain ⟨hF,hH⟩ := actual_angle_zero_first_second g₀ U Φ F H w x w0.self_of_nhds
  have hS (i j : Ix) := actual_signed_dual_quadratic_source g₀ (readRealTwo F) x J s hs hJ hMet hg
    (F x) hFs hFd rfl i j
  ext b c
  unfold trueWrittenAngleResidual actualWrittenRicciMatrix
  rw [Matrix.sub_apply,Matrix.of_apply,actualTwoFieldSource_reads]
  change ricci (registeredAngleMetric g₀ U w 0) x b c-
    (sourcePair (fun i j=>((registeredAngleMetric g₀ U w 0 x)⁻¹ : R4) i j)
       (registeredAngleFirst U Φ F H w 0 x) (registeredAngleFirst U Φ F H w 0 x) b c+
     sourcePair (fun i j=>((registeredAngleMetric g₀ U w 0 x)⁻¹ : R4) i j)
       (registeredAngleSecond U H w 0 x) (registeredAngleSecond U H w 0 x) b c)=ricci g₀ x b c-2*emStress g₀ (readRealTwo F) x b c
  rw [hF,hH,hQ,hS]
  have e : sourcePair (fun i j=>((g₀ x)⁻¹ : R4) i j) 0 0 b c=0 := by simp [sourcePair]
  rw [e,add_zero]
  -- Ricci requires the metric identity on a chart germ, not just at x.
  have hRic : ricci (registeredAngleMetric g₀ U w 0) x b c=ricci g₀ x b c := by
    have hLoc : ∀ᶠ y in 𝓝 x,∀ d a c,chartPartial (fun u=>registeredAngleMetric g₀ U w 0 u a c) y d=
        chartPartial (fun u=>g₀ u a c) y d := by
      obtain ⟨O,hO,hOpen,hxO⟩ := mem_nhds_iff.mp hMetric
      filter_upwards [hOpen.mem_nhds hxO] with y hy
      intro d a c
      have he : (fun u=>registeredAngleMetric g₀ U w 0 u a c)=ᶠ[𝓝 y] (fun u=>g₀ u a c) :=
        (show ∀ᶠ u in 𝓝 y,u∈O from hOpen.mem_nhds hy).mono
          (fun u hu=>congrArg (fun M : R4=>M a c) (hO hu))
      unfold chartPartial
      rw [he.fderiv_eq]
    have hΓ : ∀ᶠ y in 𝓝 x,∀ a i j,christoffel (registeredAngleMetric g₀ U w 0) y a i j=
        christoffel g₀ y a i j := by
      filter_upwards [hMetric,hLoc] with y hy hd
      intro a i j
      unfold christoffel
      simp only [hy,hd]
    have hDΓ (d a i j : Ix) :
        chartPartial (fun y=>christoffel (registeredAngleMetric g₀ U w 0) y a i j) x d=
        chartPartial (fun y=>christoffel g₀ y a i j) x d := by
      unfold chartPartial
      have e : (fun y=>christoffel (registeredAngleMetric g₀ U w 0) y a i j)=ᶠ[𝓝 x]
        (fun y=>christoffel g₀ y a i j) := hΓ.mono (fun _ hy=>hy a i j)
      rw [e.fderiv_eq]
    unfold ricci
    simp only [hDΓ,hΓ.self_of_nhds]
  rw [hRic]

#print axioms actual_off_shell_residual_zero_from_any_regular_angle
#print axioms actual_off_shell_angle_zero_reads_original
end
end EMClassification.Tod3.StationaryTransform
