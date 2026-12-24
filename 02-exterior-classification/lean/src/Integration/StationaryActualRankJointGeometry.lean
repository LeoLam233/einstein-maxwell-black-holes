import integration_tod3.StationaryActualRationalAngleRead
import integration_tod3.StationaryActualGenericChartMetric
import integration_tod3.StationaryConnectionFamily

/-! Joint smoothness of the actual transformed metric, inverse
and Christoffel, with exact germs. No regularity or covariance
assumption on an independently specified curvature field. -/
namespace EMClassification.Tod3.StationaryTransform
open Set Filter StationaryRicci Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_timeSlice_smooth
    (f : ℝ×SpaceTimeModel→ℝ) (θ : ℝ) (x : SpaceTimeModel)
    (h : ContDiffAt ℝ 3 f (θ,x)) :
    ContDiffAt ℝ 2 (angleTimeSlot f θ) x := by
  obtain ⟨U,hU,hF⟩ := h.contDiffOn (m:=3) le_rfl (by simp)
  obtain ⟨V,hVU,hVo,hV⟩ := mem_nhds_iff.mp hU
  have hp (p : ℝ×SpaceTimeModel) (hq : p∈V) : DifferentiableAt ℝ f p :=
    ((hF p (hVU hq)).contDiffAt (mem_of_superset (hVo.mem_nhds hq) hVU)).differentiableAt (by decide)
  have H : ContDiffAt ℝ 2 (fderiv ℝ f) (θ,x) := h.fderiv_right (m:=2) (by decide)
  have hz : ContDiffAt ℝ 2 (fun y : SpaceTimeModel=>(θ,y)) x :=
    (contDiff_const.prodMk contDiff_id).contDiffAt
  let L : ((ℝ×SpaceTimeModel)→L[ℝ] ℝ)→L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1,0):ℝ×SpaceTimeModel)
  have hB : ContDiffAt ℝ 2 (fun y=>fderiv ℝ f (θ,y) (1,0)) x :=
    L.contDiff.contDiffAt.comp x (H.comp x hz)
  have eq : angleTimeSlot f θ=ᶠ[𝓝 x] (fun y=>fderiv ℝ f (θ,y) (1,0)) :=
    (hz.continuousAt.eventually (hVo.mem_nhds hV)).mono
      (fun y hy=>actual_angle_time_slice f θ y (hp (θ,y) hy))
  exact hB.congr_of_eventuallyEq eq

theorem actual_registered_joint_den
    (U : SpaceTimeModel→ℂ) (Ω : Set SpaceTimeModel) (n : ℕ∞ω)
    (hU : ∀ y∈Ω,ContDiffAt ℝ n U y) (t : ℝ) (x : SpaceTimeModel) (hx : x∈Ω) :
    ContDiffAt ℝ n (fun p : ℝ×SpaceTimeModel=>registeredAngleD U p.1 p.2) (t,x) := by
  let D := registeredAngleDenPoly U
  have a := actual_jetPoly_joint D n x (Real.cos t) (actual_registered_den_poly_reg U x n (hU x hx)).2.2
  have b : ContDiffAt ℝ n (fun p : ℝ×SpaceTimeModel=>(Real.cos p.1,p.2)) (t,x) :=
    ((Real.contDiff_cos.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
  have c := a.comp (t,x) b
  change ContDiffAt ℝ n (fun p : ℝ×SpaceTimeModel=>D.eval p.2 (Real.cos p.1)) (t,x) at c
  simpa only [D,actual_registered_den_poly_eval,registeredChiParameter,registeredAngleD,chiAngle,cosAngle] using c

theorem actual_registered_metric_symmetry
    (g : Cov2) (U : SpaceTimeModel→ℂ) (w : ℝ→SpaceTimeModel→V4)
    (hgs : ∀ y,(g y).transpose=g y) (t : ℝ) (x : SpaceTimeModel) :
    (registeredAngleMetric g U w t x).transpose=registeredAngleMetric g U w t x := by
  unfold registeredAngleMetric transformedPhysicalMetric actualRankMetric
  simp only [Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_transpose,hgs,mul_assoc]

theorem actual_registered_metric_stationary
    (g : Cov2) (U : SpaceTimeModel→ℂ) (w : ℝ→SpaceTimeModel→V4)
    (Ω : Set SpaceTimeModel) (t : ℝ)
    (gS : ∀ i j,translationInvariantOn (eAxis 0) (fun y=>g y i j) Ω)
    (US : translationInvariantOn (eAxis 0) U Ω)
    (wS : ∀ i,translationInvariantOn (eAxis 0) (fun y=>w t y i) Ω) :
    translationInvariantOn (eAxis 0) (registeredAngleD U t) Ω ∧
      ∀ i j,translationInvariantOn (eAxis 0) (fun y=>registeredAngleMetric g U w t y i j) Ω := by
  have DS : translationInvariantOn (eAxis 0) (registeredAngleD U t) Ω := by
    intro r x hx hy
    unfold registeredAngleD
    rw [US r x hx hy]
  refine ⟨DS,fun i j r x hx hy=>?_⟩
  have eqW : w t (x+r • eAxis 0)=w t x := funext (fun k=>wS k r x hx hy)
  have eqG : g (x+r • eAxis 0)=g x := Matrix.ext (fun a b=>gS a b r x hx hy)
  change actualRankMetric (g (x+r • eAxis 0)) stationTime (w t (x+r • eAxis 0))
    (registeredAngleD U t (x+r • eAxis 0)) i j=actualRankMetric (g x) stationTime (w t x) (registeredAngleD U t x) i j
  rw [eqW,eqG,DS r x hx hy]

theorem actual_registered_joint_metric_connection
    (g : Cov2) (U : SpaceTimeModel→ℂ) (wp : SpaceTimeModel→ℝ→V4) (Ω : Set SpaceTimeModel)
    (hΩ : IsOpen Ω)
    (hU : ∀ y∈Ω,ContDiffAt ℝ ∞ U y)
    (hG : ∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) Ω)
    (hQ : ∀ i j,ContDiffOn ℝ ∞ (fun y=>((g y)⁻¹) i j) Ω)
    (hG0 : ∀ y∈Ω,IsUnit (g y).det)
    (hw : ∀ i,RationalJetOn (registeredAngleDenPoly U) Ω ∞ (fun y s=>wp y s i))
    (hW : ∀ y∈Ω,∀ s,wp y s 0=1-(registeredAngleDenPoly U).eval y s)
    (t : ℝ) (x : SpaceTimeModel) (hx : x∈Ω) (hχ : chiAngle (U x) t≠0) :
    let p := registeredAngleMetric g U (registeredParamAnglePrimitive wp)
    (∀ i j,ContDiffAt ℝ ∞ (fun b : ℝ×SpaceTimeModel=>p b.1 b.2 i j) (t,x)) ∧
    (∀ i j,ContDiffAt ℝ ∞ (fun b : ℝ×SpaceTimeModel=>((p b.1 b.2)⁻¹) i j) (t,x)) ∧
    (∀ a i j,ContDiffAt ℝ 2 (fun b : ℝ×SpaceTimeModel=>christoffel (p b.1) b.2 a i j) (t,x)) := by
  let D := registeredAngleDenPoly U
  let p := registeredAngleMetric g U (registeredParamAnglePrimitive wp)
  let q := registeredParamMetric g U wp
  have hD : ∀ y∈Ω,D.reg ∞ y := fun y hy=>(actual_registered_den_poly_reg U y ∞ (hU y hy)).2.2
  have hD3 : ∀ y∈Ω,D.reg (2+1) y :=
    fun y hy=>actual_jetPoly_reg_mono D ∞ (2+1) y (by simp) (hD y hy)
  have hD2 : ∀ y∈Ω,D.reg 2 y :=
    fun y hy=>actual_jetPoly_reg_mono D ∞ 2 y (by simp) (hD y hy)
  have hGJ : ∀ i j,RationalJetOn D Ω ∞ (fun y s=>q s y i j) :=
    actual_ratJet_rankMetric D Ω ∞ g (fun _=>stationTime) wp hΩ hD hG (fun _=>contDiffOn_const) hw
  have hQJ : ∀ i j,RationalJetOn D Ω ∞ (fun y s=>((q s y)⁻¹) i j) :=
    actual_ratJet_rankMetricInverse D Ω ∞ g (fun _=>stationTime) wp hΩ hQ hG0
      (fun _=>contDiffOn_const) hw (fun y hy s=>by simpa [stationTime,ite_mul] using hW y hy s)
  have hΓ : ∀ a i j,RationalJetOn D Ω 2 (fun y s=>christoffel (q s) y a i j) :=
    actual_ratJet_Christoffel_family D Ω 2 q hΩ hD3
      (fun i j=>actual_ratJetOn_mono D Ω ∞ (2+1) _ (by simp) (hGJ i j))
      (fun i j=>actual_ratJetOn_mono D Ω ∞ 2 _ (by simp) (hQJ i j))
  have d0 : D.eval x (Real.cos t)≠0 := by
    rw [actual_registered_den_poly_eval]
    exact (Complex.normSq_pos.mpr hχ).ne'
  have ep (u : ℝ) : q (Real.cos u)=p u :=
    (actual_registered_angle_as_parameter g U (fun _=>0) (fun _=>0) (fun _=>0) wp u x).1
  have lift (n : ℕ∞ω) (f : SpaceTimeModel→ℝ→ℝ) (hDn : ∀ y∈Ω,D.reg n y)
      (hf : RationalJetOn D Ω n f) :
      ContDiffAt ℝ n (fun b : ℝ×SpaceTimeModel=>f b.2 (Real.cos b.1)) (t,x) :=
    (actual_ratJetOn_joint D Ω n f hΩ hDn hf x (Real.cos t) hx d0).comp (t,x)
      (((Real.contDiff_cos.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)
  exact ⟨fun i j=>by simpa only [ep] using lift ∞ _ hD (hGJ i j),
    fun i j=>by simpa only [ep] using lift ∞ _ hD (hQJ i j),
    fun a i j=>by simpa only [ep] using lift 2 _ hD2 (hΓ a i j)⟩

theorem actual_registered_regular_domain
    (g : Cov2) (U : SpaceTimeModel→ℂ) (w : ℝ→SpaceTimeModel→V4)
    (Ω : Set SpaceTimeModel) (hΩ : IsOpen Ω) (t : ℝ)
    (hU : ∀ y∈Ω,DifferentiableAt ℝ U y)
    (hG : ∀ y∈Ω,(g y).det<0)
    (hW : ∀ y∈Ω,w t y 0=1-registeredAngleD U t y) :
    let A := Ω∩{y | chiAngle (U y) t≠0}
    IsOpen A ∧ (∀ y∈A,(registeredAngleMetric g U w t y).det<0) := by
  let A := Ω∩{y | chiAngle (U y) t≠0}
  constructor
  · rw [isOpen_iff_mem_nhds]
    intro y hy
    change y∈A at hy
    have C : DifferentiableAt ℝ (fun z=>chiAngle (U z) t) y :=
      (hU y hy.1).add ((differentiableAt_const _).mul ((differentiableAt_const _).sub (hU y hy.1)))
    exact inter_mem (hΩ.mem_nhds hy.1)
      (C.continuousAt.eventually (isOpen_compl_singleton.mem_nhds hy.2))
  · intro y hy
    change y∈A at hy
    have d : 0<registeredAngleD U t y := Complex.normSq_pos.mpr hy.2
    unfold registeredAngleMetric transformedPhysicalMetric
    rw [actual_rank_metric_det _ _ _ _ d.ne' (by simpa [stationTime,ite_mul] using hW y hy.1)]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos d) (hG y hy.1)

#print axioms actual_timeSlice_smooth
#print axioms actual_registered_joint_den
#print axioms actual_registered_metric_stationary
#print axioms actual_registered_joint_metric_connection
#print axioms actual_registered_regular_domain
end
end EMClassification.Tod3.StationaryTransform

