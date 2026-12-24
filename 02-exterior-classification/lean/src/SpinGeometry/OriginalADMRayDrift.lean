import C30RSeatSpin.OriginalADMLogTransport
import integration_tod3.PairedFluxActualOuterSignedRadialLogIntegral
import integration_tod3.SpinActualRegisteredGrowingRadialDerivative

/-! Genuine logarithmic transport of the raw positive ADM lapse, in the original
uncalibrated coordinates and radius, on every moving angular ray. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic PairedGeometry SwitchedFlux RestNewton StationaryRicci
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

theorem radial_read_of_the_actual_cartesian_log_jet (u:SpaceModel→ℝ) (y:SpaceModel) (B:ℝ)
    (yr:0<‖y‖) (rows:∀i:Ix3,|graphDir (endUnitAxis i) u y-y i/‖y‖^2|≤B):
    |fderiv ℝ u y y-1|≤3*‖y‖*B := by
  let r:=‖y‖
  have e:fderiv ℝ u y y=∑i:Ix3,y i*graphDir (endUnitAxis i) u y:=by
    have lin:=congrArg (fderiv ℝ u y) (sum_smul_endUnitAxis y)
    simpa only [map_sum,map_smul,smul_eq_mul,graphDir] using lin.symm
  have ss:(∑i:Ix3,(y i)^2)=r^2:=(EuclideanSpace.real_norm_sq_eq y).symm
  have full:(∑i:Ix3,y i*(y i/r^2))=1:=by
    simp only [←mul_div_assoc,←sq,←Finset.sum_div,ss]
    exact div_self (pow_ne_zero _ (show r≠0 from yr.ne'))
  have eq:fderiv ℝ u y y-1=∑i:Ix3,y i*(graphDir (endUnitAxis i) u y-y i/r^2):=by
    simp only [mul_sub,Finset.sum_sub_distrib,e,full]
  rw [eq]
  calc _≤∑i:Ix3,|y i*(graphDir (endUnitAxis i) u y-y i/r^2)|:=Finset.abs_sum_le_sum_abs _ _
       _≤∑_i:Ix3,r*B:=by
         apply Finset.sum_le_sum
         intro i _
         rw [abs_mul]
         have side:|y i|≤r:=by simpa only [r,Real.norm_eq_abs] using PiLp.norm_apply_le y i
         exact mul_le_mul side (rows i) (abs_nonneg _) yr.le
       _=3*‖y‖*B:=by simp [r,nsmul_eq_mul,mul_assoc]

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem original_positive_ADM_gives_the_integrable_logarithmic_radial_drift_on_every_true_ray
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (O:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<O.sameADMMass) :
    let L:=trueOuterErnstLapse H τ O
    let y:=fun (a:GraphUnitSphere) (t:ℝ)=>actualSpinPolarLog (a,t)
    let g:=fun a t=>fderiv ℝ (Real.log ∘ L) (y a t) (y a t)
    ∃s₀≥0,∃C≥0,∀(a:GraphUnitSphere)(s:ℝ),s₀≤s→
      (∀t≥s,HasDerivAt (fun v=>Real.log (L (y a v))) (g a t) t ∧
        |g a t-1|≤C*((1+t)/Real.exp t)) ∧
      IntegrableOn (fun t=>g a t-1) (Ici s) ∧ (∫ t in Ici s,|g a t-1|)≤4*C*Real.exp (-s/2) := by
  intro L y g
  let μ:=O.sameADMMass
  obtain ⟨R,K,kp,raw⟩:=true_original_end_pays_the_cartesian_log_lapse_and_raw_orbit_metric_first_jets H τ O mp
  obtain ⟨R₀,_,src⟩:=original_nonzero_positive_ernst_tail H τ O mp
  let cut:=max 1 (max R R₀)+1
  have cutP:0<cut:=by dsimp only [cut];linarith only [le_max_left (1:ℝ) (max R R₀)]
  let s₀:=max 0 (Real.log cut)
  have sb:0≤s₀:=le_max_left _ _
  let C:=3*K*(1+|Real.log μ|)
  have cp:0≤C:=by unfold C;positivity
  refine ⟨s₀,sb,C,cp,?_⟩
  intro a s hs
  have rad (t:ℝ):‖y a t‖=Real.exp t:=actual_spinPolarLog_radius (a,t)
  have threshold (t:ℝ) (ht:s≤t):R<‖y a t‖ ∧ R₀<‖y a t‖:=by
    have ce:cut≤Real.exp t:=by
      rw [←Real.exp_log cutP]
      exact Real.exp_le_exp.mpr ((le_max_right 0 _).trans (hs.trans ht))
    have mR:R≤max 1 (max R R₀):=(le_max_left _ _).trans (le_max_right _ _)
    have m₀:R₀≤max 1 (max R R₀):=(le_max_right _ _).trans (le_max_right _ _)
    rw [rad];dsimp only [cut] at ce
    constructor <;> linarith
  have smooth (t:ℝ) (ht:s≤t):ContDiffAt ℝ ∞ (Real.log ∘ L) (y a t):=by
    obtain ⟨p,sm⟩:=src (y a t) (threshold t ht).2.le
    exact (Real.contDiffAt_log.mpr p.ne').comp _ sm
  have ray (t:ℝ):HasDerivAt (y a) (y a t) t:=(Real.hasDerivAt_exp t).smul_const a.val
  have slope (t:ℝ) (ht:s≤t):HasDerivAt (fun v=>Real.log (L (y a v))) (g a t) t:=
    ((smooth t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (ray t)
  have pointPrice (t:ℝ) (ht:s≤t):|g a t-1|≤C*((1+t)/Real.exp t):=by
    have e:=radial_read_of_the_actual_cartesian_log_jet (Real.log ∘ L) (y a t) _
      ((rad t).symm ▸ Real.exp_pos t) (raw (y a t) (threshold t ht).1).1
    change |g a t-1|≤_ at e
    rw [rad,Real.log_div (Real.exp_pos t).ne' mp.ne',Real.log_exp] at e
    have tt:0≤t:=sb.trans (hs.trans ht)
    have logBound:1+(t-Real.log μ)≤(1+|Real.log μ|)*(1+t):=by
      nlinarith only [neg_le_abs (Real.log μ),mul_nonneg (abs_nonneg (Real.log μ)) tt]
    have expP:=Real.exp_pos t
    calc
      _≤3*Real.exp t*(K*((1+(t-Real.log μ))/(Real.exp t)^2)):=e
      _=3*K*((1+(t-Real.log μ))/Real.exp t):=by field_simp <;> ring
      _≤3*K*(((1+|Real.log μ|)*(1+t))/Real.exp t):=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right logBound expP.le) (by positivity)
      _=C*((1+t)/Real.exp t):=by unfold C;ring
  let E:=fun t=>g a (max s t)
  have ce:Continuous E:=by
    apply continuous_iff_continuousAt.mpr
    intro t
    let z:=max s t
    have fd:ContinuousAt (fderiv ℝ (Real.log ∘ L)) (y a z):=((smooth z (le_max_left _ _)).fderiv_right (m:=0) (by simp)).continuousAt
    have f:ContinuousAt (fun t=>max s t) t:=(continuous_const.max continuous_id).continuousAt
    have gc:ContinuousAt (g a) z:=(fd.comp (ray z).continuousAt).clm_apply (ray z).continuousAt
    exact gc.comp f
  obtain ⟨integral,bound⟩:=actual_log_cylinder_signed_error_has_uniform_integral E ce s C (sb.trans hs) cp (by
    intro t ht
    simpa only [E,max_eq_right ht,Real.log_exp] using pointPrice t ht)
  have eq:EqOn (fun t=>E t-1) (fun t=>g a t-1) (Ici s):=fun t ht=>by simp only [E,max_eq_right (show s≤t from ht)]
  refine ⟨fun t ht=>⟨slope t ht,pointPrice t ht⟩,integral.congr_fun eq measurableSet_Ici,?_⟩
  calc (∫t in Ici s,|g a t-1|)=(∫t in Ici s,|E t-1|):=setIntegral_congr_fun measurableSet_Ici (fun t ht=>congrArg abs (eq ht).symm)
       _≤_:=bound

#print axioms original_positive_ADM_gives_the_integrable_logarithmic_radial_drift_on_every_true_ray
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin