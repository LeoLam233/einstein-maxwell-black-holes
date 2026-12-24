import integration_tod3.StationaryActualNormalizedAngleChart
import integration_tod3.StationaryActualRankJointGeometry
import integration_tod3.StationaryActualAngularContractionsReg

/-! Feed the actual registered deformation through the angular
Ricci identity. All C/E and Christoffel germs are produced from
the same normalized smooth stationary family. Only the actual
Maxwell closure of B=dζ remains as the source-side premise. -/
namespace EMClassification.Tod3.StationaryTransform
open Set Filter StationaryRicci
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actual_registered_angular_Ricci_producer
    (g : Cov2) (U : SpaceTimeModel→ℂ) (wp : SpaceTimeModel→ℝ→V4)
    (Ω : Set SpaceTimeModel) (hΩ : IsOpen Ω)
    (hU : ∀ y∈Ω,ContDiffAt ℝ ∞ U y)
    (hG : ∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) Ω)
    (hQ : ∀ i j,ContDiffOn ℝ ∞ (fun y=>((g y)⁻¹) i j) Ω)
    (hNeg : ∀ y∈Ω,(g y).det<0)
    (hSym : ∀ y,(g y).transpose=g y)
    (hw : ∀ i,RationalJetOn (registeredAngleDenPoly U) Ω ∞ (fun y s=>wp y s i))
    (hW : ∀ y∈Ω,∀ s,wp y s 0=1-(registeredAngleDenPoly U).eval y s)
    (gS : ∀ i j,translationInvariantOn (eAxis 0) (fun y=>g y i j) Ω)
    (US : translationInvariantOn (eAxis 0) U Ω)
    (wS : ∀ t i,translationInvariantOn (eAxis 0) (fun y=>wp y (Real.cos t) i) Ω)
    (t : ℝ) (x : SpaceTimeModel) (hx : x∈Ω) (hχ : chiAngle (U x) t≠0)
    (Max : let w := registeredParamAnglePrimitive wp
      let p := registeredAngleMetric g U w
      let ζ := actualAngleZetaField (registeredAngleD U) w t
      ∀ i j k,exteriorDerivative (hodgeTwo (p t) (writtenZetaExterior ζ)) x i j k=0)
    (i j : Ix) :
    let w := registeredParamAnglePrimitive wp
    let p := registeredAngleMetric g U w
    let ζ := actualAngleZetaField (registeredAngleD U) w t
    HasDerivAt (fun θ=>ricci (p θ) x i j)
      (rankOneRicciSlot (fun b=>ricci (p t) x b 0) (ζ x) i j+
        actualAngularRicciResidual (p t) ζ x i j) t := by
  let w := registeredParamAnglePrimitive wp
  let p := registeredAngleMetric g U w
  let D := registeredAngleD U
  let Dp := registeredAngleDenPoly U
  let ζ := actualAngleZetaField D w t
  let σ := actualAngleSigma D t
  let O := Ω∩{y | chiAngle (U y) t≠0}
  have wT (a : ℝ) (y : SpaceTimeModel) (hy : y∈Ω) : w a y 0=1-D a y := by
    have f := hW y hy (Real.cos a)
    rw [actual_registered_den_poly_eval] at f
    exact f
  have regRead := actual_registered_regular_domain g U w Ω hΩ t
    (fun y hy=>(hU y hy).differentiableAt (by simp)) hNeg (fun y hy=>wT t y hy)
  have OO : IsOpen O := regRead.1
  have hxO : x∈O := ⟨hx,hχ⟩
  have negP (y : SpaceTimeModel) (hy : y∈O) : (p t y).det<0 := regRead.2 y hy
  have unitP (y : SpaceTimeModel) (hy : y∈O) : IsUnit (p t y).det :=
    isUnit_iff_ne_zero.mpr (negP y hy).ne
  have joint (y : SpaceTimeModel) (hy : y∈O) := actual_registered_joint_metric_connection g U wp Ω hΩ hU hG hQ
    (fun y hy=>isUnit_iff_ne_zero.mpr (hNeg y hy).ne) hw hW t y hy.1 hy.2
  have pairA (y : SpaceTimeModel) (n : ℕ∞ω) :
      ContDiffAt ℝ n (fun z : SpaceTimeModel=>(t,z)) y :=
    (contDiff_const.prodMk contDiff_id).contDiffAt
  have pairB (y : SpaceTimeModel) (n : ℕ∞ω) :
      ContDiffAt ℝ n (fun a : ℝ=>(a,y)) t :=
    (contDiff_id.prodMk contDiff_const).contDiffAt
  have pReg (a b : Ix) (y : SpaceTimeModel) (hy : y∈O) :
      ContDiffAt ℝ ∞ (fun z=>p t z a b) y := ((joint y hy).1 a b).comp y (pairA y ∞)
  have ΓReg (a b c : Ix) (y : SpaceTimeModel) (hy : y∈O) :
      ContDiffAt ℝ 2 (fun z=>christoffel (p t) z a b c) y := ((joint y hy).2.2 a b c).comp y (pairA y 2)
  have invReg (a b : Ix) (y : SpaceTimeModel) (hy : y∈O) :
      ContDiffAt ℝ ∞ (fun z=>((p t z)⁻¹) a b) y := ((joint y hy).2.1 a b).comp y (pairA y ∞)
  have geom (y : SpaceTimeModel) (hy : y∈O) : MetricConnectionAt (p t) y :=
    actual_genericChartMetricConnectionAt (p t) O OO
      (fun a b z hz=>(pReg a b z hz).contDiffWithinAt)
      (fun z a b=>congrArg (fun R : R4=>R b a) (actual_registered_metric_symmetry g U w hSym t z))
      (fun z hz=>(negP z hz).ne) y hy
  have dJ (y : SpaceTimeModel) (hy : y∈Ω) (n : ℕ∞ω) (hn : n≤∞) :
      ContDiffAt ℝ n (fun b : ℝ×SpaceTimeModel=>D b.1 b.2) (t,y) :=
    actual_registered_joint_den U Ω n (fun z hz=>(hU z hz).of_le hn) t y hy
  have wJ (a : Ix) (y : SpaceTimeModel) (hy : y∈O) :
      ContDiffAt ℝ ∞ (fun b : ℝ×SpaceTimeModel=>w b.1 b.2 a) (t,y) := by
    have hD (z : SpaceTimeModel) (hz : z∈Ω) : Dp.reg ∞ z :=
      (actual_registered_den_poly_reg U z ∞ (hU z hz)).2.2
    have d0 : Dp.eval y (Real.cos t)≠0 := by
      rw [actual_registered_den_poly_eval]
      exact (Complex.normSq_pos.mpr hy.2).ne'
    exact (actual_ratJetOn_joint Dp Ω ∞ _ hΩ hD (hw a) y (Real.cos t) hy.1 d0).comp (t,y)
      (((Real.contDiff_cos.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)
  have hσ (y : SpaceTimeModel) (hy : y∈O) : ContDiffAt ℝ 2 σ y := by
    have r := actual_timeSlice_smooth _ t y (dJ y hy.1 3 (by simp))
    have d : ContDiffAt ℝ 2 (D t) y := (dJ y hy.1 2 (by simp)).comp y (pairA y 2)
    exact r.div d (Complex.normSq_pos.mpr hy.2).ne'
  have hζ (a : Ix) (y : SpaceTimeModel) (hy : y∈O) : ContDiffAt ℝ 2 (fun z=>ζ z a) y := by
    have r := actual_timeSlice_smooth _ t y ((wJ a y hy).of_le (by simp : (3:ℕ∞ω)≤∞))
    have sw : ContDiffAt ℝ 2 (fun z=>w t z a) y := ((wJ a y hy).of_le (by simp)).comp y (pairA y 2)
    exact r.sub ((hσ y hy).mul sw)
  have zReg (y : SpaceTimeModel) (hy : y∈O) :=
    actual_angular_contractions_chartReg (p t) ζ σ y
      (fun a b=>(pReg a b y hy).differentiableAt (by simp))
      (fun a b=>(invReg a b y hy).differentiableAt (by simp))
      (fun a b c=>(ΓReg a b c y hy).differentiableAt (by decide))
      (fun a=>hζ a y hy) (hσ y hy)
  have invPhi (y : SpaceTimeModel) (hy : y∈O) (a b : Ix) :
      DifferentiableAt ℝ (fun u=>((p u y)⁻¹) a b) t := by
    have R := ((joint y hy).2.1 a b).comp t (pairB y ∞)
    exact R.differentiableAt (by simp)
  have nearUnit (y : SpaceTimeModel) (hy : y∈O) : ∀ᶠ a in 𝓝 t,IsUnit (p a y).det := by
    have C := (dJ y hy.1 2 (by simp)).comp t (pairB y 2)
    have c : ContinuousAt (fun a=>D a y) t := C.continuousAt
    filter_upwards [c.eventually (isOpen_Ioi.mem_nhds (Complex.normSq_pos.mpr hy.2))] with a ha
    have hDet := actual_rank_metric_det (g y) stationTime (w a y) (D a y) ha.ne'
      (by simpa [stationTime,ite_mul] using wT a y hy.1)
    change IsUnit (actualRankMetric (g y) stationTime (w a y) (D a y)).det
    rw [hDet]
    exact isUnit_iff_ne_zero.mpr (mul_neg_of_pos_of_neg (sq_pos_of_pos ha) (hNeg y hy.1)).ne
  have symAngle (y : SpaceTimeModel) (a b : Ix) :
      metricAnglePerturbation p t y a b=metricAnglePerturbation p t y b a := by
    unfold metricAnglePerturbation angleTimeSlot
    congr 1
    funext u
    exact congrArg (fun R : R4=>R b a) (actual_registered_metric_symmetry g U w hSym u y)
  have torΓ (y : SpaceTimeModel) (hy : y∈O) (a b c : Ix) :
      christoffel (p t) y a b c=christoffel (p t) y a c b :=
    actual_writtenGamma_torsion (p t) y (geom y hy) a b c
  have derΓ (y : SpaceTimeModel) (hy : y∈O) (a b c : Ix) :
      HasDerivAt (fun u=>christoffel (p u) y a b c) (covariantProductionConnectionAngle p t y a b c) t :=
    actual_christoffel_has_covariant_angle_derivative p t y
      (fun i j=>((joint y hy).1 i j).of_le (by simp)) (invPhi y hy) (unitP y hy) (nearUnit y hy)
      (symAngle y) (torΓ y hy) a b c
  have torD (y : SpaceTimeModel) (hy : y∈O) (a b c : Ix) :
      covariantProductionConnectionAngle p t y a b c=covariantProductionConnectionAngle p t y a c b := by
    have e : (fun u=>christoffel (p u) y a b c)=(fun u=>christoffel (p u) y a c b) := by
      funext u
      unfold christoffel
      congr 1
      apply Finset.sum_congr rfl; intro k _
      have P : (fun z=>p u z b c)=(fun z=>p u z c b) :=
        funext (fun z=>congrArg (fun R : R4=>R c b) (actual_registered_metric_symmetry g U w hSym u z))
      rw [P]
      ring
    have E := derΓ y hy a b c
    rw [e] at E
    exact E.unique (derΓ y hy a c b)
  have dd (y : SpaceTimeModel) (hy : y∈O) : DifferentiableAt ℝ (fun u=>D u y) t := by
    have R := (dJ y hy.1 2 (by simp)).comp t (pairB y 2)
    exact R.differentiableAt (by decide)
  have dw (y : SpaceTimeModel) (hy : y∈O) (a : Ix) : DifferentiableAt ℝ (fun u=>w u y a) t := by
    have R := (wJ a y hy).comp t (pairB y ∞)
    exact R.differentiableAt (by simp)
  have σnorm (y : SpaceTimeModel) (hy : y∈O) : ζ y 0= -σ y :=
    actual_sigma_zeta_normalized_chart D w t y (Complex.normSq_pos.mpr hy.2).ne' (dd y hy) (dw y hy)
      (Filter.Eventually.of_forall (fun u=>wT u y hy.1))
  have rank (y : SpaceTimeModel) (hy : y∈O) (a b : Ix) :
      metricAnglePerturbation p t y a b=writtenRankMetric (p t) σ (writtenStationaryY (p t)) ζ y a b :=
    actual_rankMetric_writtenAnglePerturbation g D w t y (Complex.normSq_pos.mpr hy.2).ne' (dd y hy) (dw y hy)
      (wT t y hy.1) (hSym y) a b
  have Bstation (u : ℝ) := actual_registered_metric_stationary g U w Ω u gS US (wS u)
  have Zstation := (actual_sigma_zeta_stationary_chart D w t Ω
    (Filter.Eventually.of_forall (fun u=>(Bstation u).1))
    (fun i=>Filter.Eventually.of_forall (fun u=>wS u i))).2
  have hgO : ∀ i j,DifferentiableOn ℝ (fun z=>p t z i j) O :=
    fun a b y hy=>((pReg a b y hy).differentiableAt (by simp)).differentiableWithinAt
  have eO : ∀ᶠ y in 𝓝 x,y∈O := OO.mem_nhds hxO
  exact actual_stationary_angular_Ricci p t σ ζ O OO x hxO i j geom unitP hσ
    (fun a b r y hy hz=>(Bstation t).2 a b r y hy.1 hz.1)
    (fun a r y hy hz=>Zstation a r y hy.1 hz.1) hgO
    (fun a y hy=>((hζ a y hy).differentiableAt (by decide)).differentiableWithinAt)
    (fun a b c y hy=>((ΓReg a b c y hy).differentiableAt (by decide)).differentiableWithinAt)
    (fun a b y hy=>((zReg y hy).2.1 a b).differentiableWithinAt)
    σnorm rank (zReg x hxO).1
    (fun a b=>(invReg a b x hxO).differentiableAt (by simp))
    (eO.mono negP) Max (joint x hxO).2.2
    (eO.mono derΓ) (eO.mono torD)
    (zReg x hxO).2.2.1 (zReg x hxO).2.2.2

#print axioms actual_registered_angular_Ricci_producer
end
end EMClassification.Tod3.StationaryTransform

