import C30RSeatSpin.OriginalADMFirstJet
import integration_tod3.RestActualOriginalOrbitGammaTail

/-! The logarithmic radial transport price in the literal original
Cartesian coordinates. The physical ADM mass is never set equal to 1.
The additional orbit metric estimate comes from the same H and receipt. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Tod4 SpinClifford RestHarmonic PairedGeometry SwitchedFlux RestNewton StationaryRicci
open scoped Topology ContDiff Manifold
noncomputable section
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem logarithmic_first_price (r l A Q d c:ℝ) (rp:0<r) (lp:0≤l) (qp:0<Q) (large:r≤2*Q)
    (q:|Q-r|≤A*l) (j:|d-c|≤A*l/r) (cn:|c|≤1) :
    |d/Q-c/r|≤(4*A)*l/r^2 := by
  have b1:|r*(d-c)|≤A*l:=by
    rw [abs_mul,abs_of_pos rp,mul_comm]
    exact (le_div_iff₀ rp).mp j
  have b2:|(r-Q)*c|≤A*l:=by
    rw [abs_mul,abs_sub_comm]
    exact (mul_le_mul q cn (abs_nonneg _) ((abs_nonneg _).trans q)).trans_eq (mul_one _)
  have h:|r*(d-c)+(r-Q)*c|≤2*(A*l):=(abs_add_le ..).trans (by linarith only [b1,b2])
  have frac:0≤r/Q:=div_nonneg rp.le qp.le
  have le:r/Q≤2:=(div_le_iff₀ qp).2 (by linarith only [large])
  apply (le_div_iff₀ (sq_pos_of_pos rp)).2
  calc |d/Q-c/r| * r^2=|(d/Q-c/r)*r^2|:=by rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
       _=|(r/Q)*(r*(d-c)+(r-Q)*c)|:=by congr 1;field_simp;ring
       _≤2*(2*(A*l)):=by
         rw [abs_mul,abs_of_nonneg frac]
         exact mul_le_mul le h (abs_nonneg _) (by norm_num)
       _=4*A*l:=by ring

theorem mass_coordinate_log_price_uses_the_unscaled_original_lapse (H:ClassificationInput (M:=M) (S:=S))
    (τ:ℝ) (O:RestActualOriginalPhysicalEndReceipt H τ) (mp:0<O.sameADMMass) :
    let L:=trueOuterErnstLapse H τ O
    let μ:=O.sameADMMass
    ∃R≥1,∃K≥0,∀x:SpaceModel,R<‖x‖→∀i:Ix3,
      |μ*graphDir (endUnitAxis i) (Real.log ∘ L) (μ•x)-x i/‖x‖^2|≤K*(1+Real.log ‖x‖)/‖x‖^2 := by
  intro L μ
  let Q:=fun x:SpaceModel=>L (μ • x)
  obtain ⟨R,r1,A,an,h⟩:=original_positive_ADM_mass_fixes_the_entire_first_jet_of_its_true_lapse H τ O mp
  obtain ⟨R₀,_,lp⟩:= original_nonzero_positive_ernst_tail H τ O mp
  have hlim:=rest_actual_log_over_radius_zero.const_mul A
  rw [mul_zero] at hlim
  obtain ⟨T,small⟩:=eventually_atTop.mp (hlim.eventually_le_const (by norm_num : (0:ℝ)<1/2))
  let cut:=max R (max (R₀/μ) T)
  refine ⟨cut,r1.trans (le_max_left _ _),4*A,by positivity,?_⟩
  intro x hx i
  let r:=‖x‖
  let l:=1+Real.log r
  have hr:R<r:=(le_max_left _ _).trans_lt hx
  have xR:R₀<‖μ • x‖:=by
    rw [norm_smul,Real.norm_of_nonneg mp.le,mul_comm μ]
    exact (div_lt_iff₀ mp).mp (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx)
  obtain ⟨qp,sm⟩:=lp (μ • x) xR.le
  have rp:0<r:=zero_lt_one.trans_le (r1.trans hr.le)
  have lr:0≤l:=by dsimp only [l];linarith only [Real.log_nonneg (r1.trans hr.le)]
  have Al:A*l/r≤1/2:=by simpa only [←mul_div_assoc] using small r (((le_max_right _ _).trans (le_max_right _ _)).trans hx.le)
  have qBig:r≤2*Q x:=by
    have pp:|Q x-r|≤A*l:=(h x hr).1
    linarith only [(div_le_iff₀ rp).mp Al,(abs_le.mp pp).1]
  have Ld:DifferentiableAt ℝ L (μ • x):=sm.differentiableAt (by simp)
  have Llog:HasFDerivAt (Real.log ∘ L) ((L (μ • x))⁻¹ • fderiv ℝ L (μ • x)) (μ • x):=
    (Real.hasDerivAt_log qp.ne').comp_hasFDerivAt _ Ld.hasFDerivAt
  have scale:HasFDerivAt (fun y:SpaceModel=>μ • y) (μ • ContinuousLinearMap.id ℝ SpaceModel) x:=
    (hasFDerivAt_id (𝕜:=ℝ) x).const_smul μ
  have scaleL:HasFDerivAt Q ((fderiv ℝ L (μ • x)).comp (μ • ContinuousLinearMap.id ℝ SpaceModel)) x:=
    Ld.hasFDerivAt.comp x scale
  have price:=logarithmic_first_price r l A (Q x) (graphDir (endUnitAxis i) Q x) (x i/r)
    rp lr qp qBig (h x hr).1 ((h x hr).2 i) (by rw [abs_div,abs_of_pos rp];exact (div_le_one rp).2 (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i))
  have eq:μ*graphDir (endUnitAxis i) (Real.log ∘ L) (μ • x)=graphDir (endUnitAxis i) Q x/Q x:=by
    unfold graphDir
    rw [Llog.fderiv,scaleL.fderiv]
    simp [Q,div_eq_mul_inv]
    ring
  rw [eq]
  simpa only [r,l,div_div,←sq] using price

theorem true_original_end_pays_the_cartesian_log_lapse_and_raw_orbit_metric_first_jets
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (O:RestActualOriginalPhysicalEndReceipt H τ)
    (mp:0<O.sameADMMass) :
    let L:=trueOuterErnstLapse H τ O
    let μ:=O.sameADMMass
    let C:=O.A.toPhysicalChart
    ∃R,∃K≥0,∀y:SpaceModel,R<‖y‖→
      (∀i:Ix3,|graphDir (endUnitAxis i) (Real.log ∘ L) y - y i/‖y‖^2|≤
        K*((1+Real.log (‖y‖/μ))/‖y‖^2)) ∧
      ∀i j:Ix3,|restActualPhysicalOrbitMetric C.metric (restTimeWrittenSlice τ y) i j-restActualOrbitDelta i j|≤
        K*((1+Real.log ‖y‖)/‖y‖^2) ∧ ∀k:Ix3,
          |graphDir (endUnitAxis k) (fun z=>restActualPhysicalOrbitMetric C.metric (restTimeWrittenSlice τ z) i j) y|≤
            K*((1+Real.log ‖y‖)/‖y‖^3) := by
  intro L μ C
  obtain ⟨A,a1,B,b0,log⟩:=mass_coordinate_log_price_uses_the_unscaled_original_lapse H τ O mp
  obtain ⟨G,K,k0,g⟩:=rest_actual_same_physical_orbit_gamma_log_first_jet O.critical O.cutDomain
  let cut:=max (max (A*μ) G) 1
  refine ⟨cut,max (B*μ) K,le_trans k0 (le_max_right _ _),?_⟩
  intro y hy
  have r1:1≤‖y‖:=(le_max_right _ _).trans hy.le
  have rp:0<‖y‖:=zero_lt_one.trans_le r1
  have yA:A<‖y‖/μ:=(lt_div_iff₀ mp).2 (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hy)
  have wr:0≤1+Real.log ‖y‖:=by linarith only [Real.log_nonneg r1]
  have wu:0≤1+Real.log (‖y‖/μ):=by linarith only [Real.log_nonneg (a1.trans yA.le)]
  constructor
  · intro i
    let x:=μ⁻¹ • y
    have xr:‖x‖=‖y‖/μ:=by rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr mp).le,inv_mul_eq_div]
    have xy:μ • x=y:=by rw [show x=μ⁻¹ • y from rfl,smul_smul,mul_inv_cancel₀ mp.ne',one_smul]
    have p:=log x (xr ▸ yA) i
    rw [xy,xr] at p
    change |μ*graphDir (endUnitAxis i) (Real.log ∘ L) y-(μ⁻¹*y i)/(‖y‖/μ)^2|≤_ at p
    have corr:(μ⁻¹*y i)/(‖y‖/μ)^2=μ*(y i/‖y‖^2):=by field_simp
    rw [corr,←mul_sub,abs_mul,abs_of_pos mp] at p
    have raw:|graphDir (endUnitAxis i) (Real.log ∘ L) y-y i/‖y‖^2|≤(B*μ)*((1+Real.log (‖y‖/μ))/‖y‖^2):=by
      have convert:B*(1+Real.log (‖y‖/μ))/(‖y‖/μ)^2=μ*((B*μ)*((1+Real.log (‖y‖/μ))/‖y‖^2)):=by field_simp <;> ring
      rw [convert] at p
      exact (mul_le_mul_iff_right₀ mp).mp p
    exact raw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg wu (sq_nonneg _)))
  · intro i j
    have gg:=g y (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hy) i j
    exact ⟨gg.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg wr (sq_nonneg _))),
      fun k=>(gg.2 k).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg wr (pow_nonneg rp.le _)))⟩

#print axioms true_original_end_pays_the_cartesian_log_lapse_and_raw_orbit_metric_first_jets
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin