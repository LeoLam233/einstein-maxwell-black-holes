import C30RSeat03JointEstimate
import C30RSeat03CornerCutEstimate
import C30RSeat03CornerCutRead
import C30RSeat03CornerParity

open Set Filter Function Matrix Metric
open scoped BigOperators Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- Both signs on the same physical cutoff and unmodified collar. The common
band 1/2≤ρ/e≤2 includes the inner transition. The cutoff reads the true angular
foot of each event; its derivative and the time derivative of the graph normal
are retained. Written for any smooth ratio profile, hence in particular for a
profile that is zero below 1/2 and one above 1. -/
theorem c30r_one_end_barrier_price_on_every_parameter_and_physical_angle_of_one_compact_family
    (G : ℝ→C30RCornerCoord→Matrix Ix4 Ix4 ℝ) (κ L p : ℝ)
    (χ:ℝ→ℝ) (cs:ContDiff ℝ ∞ χ) (U : Set C30RJointDomain) (oU : IsOpen U)
    (reg : ∀ i j,ContDiffOn ℝ ∞ (fun x=>G x.1 x.2 i j) U)
    (sym : ∀ x∈U,(G x.1 x.2).transpose=G x.1 x.2)
    (Y:Set C30RJointCenter) (compactY:IsCompact Y)
    (base:∀ y∈Y,(y.1,![0,0,y.2.1,y.2.2])∈U)
    (trace:∀ y∈Y,∃ C>0,∃ h:Matrix (Fin 2) (Fin 2) ℝ,0<h.det ∧ G y.1 ![0,0,y.2.1,y.2.2]=c30rRindlerCov C 1 1 h)
    (k : 0<κ) (l : 0<L) (pa : 0<p) (p1 : p<1)
    (Z : Set SpaceTimeModel) (compact : IsCompact Z) (band : ∀ z∈Z,z 1∈Icc (1/2:ℝ) 2) :
    ∃ η>0,∃ m>0,∀ e:ℝ,0<e → e<η → ∀ y∈Y,∀ z∈Z,
      let V := (c30rCornerRegEvent κ y.2.1 y.2.2 ⁻¹' (c30rJointSlice U y.1)) ∩ (c30rCornerRegEvent κ y.2.1 y.2.2 ⁻¹' (c30rCornerAngularFoot ⁻¹' (c30rJointSlice U y.1)))
      let M := c30rCornerRatioCut (G y.1) κ y.2.1 y.2.2 χ
      let g : Cov2 := fun x=>M (e,e^p,x)
      (e,e^p,z)∈c30rCornerCutRoom M L p V ∧ (e,-e^p,z)∈c30rCornerCutRoom M L p V ∧
      chartVectorDivergence g (stationaryGraphNormalCoord g (c30rCornerNativeSlope L p (e^p))) z ≤ -m*e^p ∧
      m*e^p ≤ chartVectorDivergence g (stationaryGraphNormalCoord g (c30rCornerNativeSlope L p (-(e^p)) )) z := by
  let T := κ*L*p
  let A := 1/(2*T*(2:ℝ)^p)
  have T0 : 0<T := by dsimp [T]; positivity
  have two : 0<(2:ℝ)^p := Real.rpow_pos_of_pos (by norm_num) _
  have A0 : 0<A := by dsimp [A]; positivity
  let W := (Icc (-A) A) ×ˢ Z
  have fin : IsCompact W := isCompact_Icc.prod compact
  have rr (q : ℝ×SpaceTimeModel) (hw:q∈W) : 0<q.2 1 := (by norm_num : (0:ℝ)<1/2).trans_le (band q.2 hw.2).1
  have spac (q : ℝ×SpaceTimeModel) (hw:q∈W) : 0<1-(κ*L*p*q.1)^2*(q.2 1)^(2*p) := by
    obtain ⟨r1,r2⟩ := band q.2 hw.2
    have qA : |q.1|≤A := abs_le.mpr hw.1
    have R := Real.rpow_le_rpow (rr q hw).le r2 pa.le
    have S := mul_le_mul (mul_le_mul_of_nonneg_left qA T0.le) R (Real.rpow_nonneg (rr q hw).le _) (mul_nonneg T0.le A0.le)
    have norm : (T*A)*(2:ℝ)^p=1/2 := by dsimp [A]; field_simp [T0.ne',two.ne']
    rw [norm] at S
    have Z0 : 0≤T*(abs q.1)*(q.2 1)^p := by positivity
    have eq := (c30r_Rindler_slope_and_spacelike_factor κ L p (q.2 1) (rr q hw)).2.2
    have P : (κ*L*p*q.1)^2*(q.2 1)^(2*p)=(T*(abs q.1)*(q.2 1)^p)^2 := by
      rw [←eq]; simp only [mul_pow,sq_abs,T]
    rw [P]
    change 0<1-(T*(abs q.1)*(q.2 1)^p)^2
    nlinarith only [S,Z0,mul_nonneg (sub_nonneg.mpr S) (by linarith only [Z0] : 0≤1/2+T*(abs q.1)*(q.2 1)^p)]
  obtain ⟨ε,ep,K,K0,price⟩ := c30r_common_four_dimensional_curvature_error_for_a_compact_family_of_metrics_and_real_angular_centers
    G κ L p χ cs U oU reg k (Y ×ˢ W) (compactY.prod fin)
    (fun q h=>base q.1 h.1) (fun q h=>trace q.1 h.1) (fun q h=>rr q.2 h.2) (fun q h=>spac q.2 h.2)
  let center:=fun y:C30RJointCenter=>(y.1,(![0,0,y.2.1,y.2.2]:C30RCornerCoord))
  have cs0 : Continuous center := by
    apply Continuous.prodMk continuous_fst;apply continuous_pi;intro i; fin_cases i <;> simp [center] <;> fun_prop
  have cv := (reg 1 1).continuousOn.comp cs0.continuousOn (fun y hy=>base y hy)
  obtain ⟨cb,sup⟩:=compactY.exists_bound_of_continuousOn cv
  let Cmax:=max 1 cb
  have cm:0<Cmax:=zero_lt_one.trans_le (le_max_left _ _)
  let D := κ*L*p*(p+1)/Real.sqrt Cmax
  have D0 : 0<D := by dsimp [D]; positivity
  let b := D/(8*(K+1))
  have b0 : 0<b := by dsimp [b]; positivity
  have cp (a:ℝ) (h:0<a) : ContinuousAt (fun e:ℝ=>e^a) 0 :=
    Real.continuousAt_rpow_const _ _ (Or.inr h.le)
  have get (a B:ℝ) (ha:0<a) (hB:0<B) : ∀ᶠ e:ℝ in 𝓝 0,e^a<B := by
    have hb : (0:ℝ)^a<B := by simpa [Real.zero_rpow ha.ne'] using hB
    exact (cp a ha).eventually (gt_mem_nhds hb)
  obtain ⟨v,v0,vsmall⟩ := Metric.eventually_nhds_iff.mp
    ((get p A pa A0).and (get (1-p) b (sub_pos.mpr p1) b0))
  refine ⟨min v ε,lt_min v0 ep,D/8,by positivity,?_⟩
  intro e e0 es y hy z hz V M
  let y₁:=y.2.1;let y₂:=y.2.2
  obtain ⟨os,rs⟩:=c30r_joint_geometry_has_its_own_regular_fixed_parameter_slice G y.1 U oU reg
  obtain ⟨C,c,h,hd,t⟩:=trace y hy
  obtain ⟨vo,ms,_⟩ := c30r_ratio_cut_of_same_real_metric_and_its_own_zero_section_is_a_smooth_true_metric_family
    (G y.1) κ y₁ y₂ χ cs (c30rJointSlice U y.1) os rs
  have d0 : dist e 0<v := by simpa [Real.dist_eq,abs_of_pos e0] using (lt_min_iff.mp es).1
  obtain ⟨eA,esmall⟩ := vsmall d0
  have ea : 0<e^p := Real.rpow_pos_of_pos e0 _
  have w : (e^p,z)∈W := ⟨⟨(neg_nonpos.mpr A0.le).trans ea.le,eA.le⟩,hz⟩
  have wn : (-(e^p),z)∈W := ⟨⟨neg_le_neg eA.le,(neg_nonpos.mpr ea.le).trans A0.le⟩,hz⟩
  obtain ⟨inO,Herr⟩ := price (y,e^p,z) ⟨hy,w⟩ e (by simpa [abs_of_pos e0] using (lt_min_iff.mp es).2.le)
  obtain ⟨inN,Nerr⟩ := price (y,-(e^p),z) ⟨hy,wn⟩ e (by simpa [abs_of_pos e0] using (lt_min_iff.mp es).2.le)
  refine ⟨inO,inN,?_⟩
  have mSym : (M (e,e^p,z)).transpose=M (e,e^p,z) := by
    let f := c30rCornerScaledFrame κ (fun i=>z i)
    let q := c30rCornerRegEvent κ y₁ y₂ (e,e^p,z)
    let s := χ (z 1)
    have raw (g:Matrix Ix4 Ix4 ℝ) (gs:g.transpose=g) : (f.transpose*g*f).transpose=f.transpose*g*f := by
      rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,gs,mul_assoc]
    change ((1-s) • (f.transpose * G y.1 (c30rCornerAngularFoot q) * f)+s • (f.transpose*G y.1 q*f)).transpose=_
    rw [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,raw _ (sym _ inO.1.2),raw _ (sym _ inO.1.1)]
    rfl
  have back (b:ℝ) (iO:(e,b,z)∈c30rCornerCutRoom M L p V) :=
    c30r_actual_ratio_cut_tensor_mean_is_the_physical_four_divergence M L p e b z V vo ms iO (show (M (e,b,z)).transpose=M (e,b,z) from mSym)
  change chartVectorDivergence (fun x=>M (e,e^p,x)) (stationaryGraphNormalCoord (fun x=>M (e,e^p,x)) (c30rCornerNativeSlope L p (e^p))) z ≤ _ ∧
    _ ≤ chartVectorDivergence (fun x=>M (e,-(e^p),x)) (stationaryGraphNormalCoord (fun x=>M (e,-(e^p),x)) (c30rCornerNativeSlope L p (-(e^p)))) z
  rw [←back (e^p) inO,←back (-(e^p)) inN]
  have H0 := c30r_zero_scale_angular_and_time_derivatives_cancel_in_the_same_true_radial_margin (G y.1) κ
    y₁ y₂ L p (e^p) C h (c30rJointSlice U y.1) os rs (base y hy) t c k hd l pa ea z (rr _ w) (spac _ w)
  have r1 := (band z hz).1
  have r2 := (band z hz).2
  have rp : 1/2≤(z 1)^p := by
    have H := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)≤1) p1.le
    exact (by simpa only [Real.rpow_one] using H : 1/2≤(1/2:ℝ)^p).trans (Real.rpow_le_rpow (by norm_num) r1 pa.le)
  have non : 0<(z 1)^(p-1) := Real.rpow_pos_of_pos (rr _ w) _
  have mulr := (c30r_Rindler_slope_and_spacelike_factor κ L p (z 1) (rr _ w)).1
  have rmin : 1/4≤(z 1)^(p-1) := by
    linarith only [rp.trans_eq mulr.symm,mul_le_mul_of_nonneg_right r2 non.le]
  have Cid : G (center y).1 (center y).2 1 1=C := by rw [show G (center y).1 (center y).2=_ from t];simp [c30rRindlerCov]
  have cM : C≤Cmax := by
    have H := sup y hy
    change ‖G (center y).1 (center y).2 1 1‖≤cb at H
    rw [Cid,Real.norm_eq_abs,abs_of_pos c] at H
    exact H.trans (le_max_right _ _)
  have rat : D ≤ κ*L*p*(p+1)/Real.sqrt C := div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr c) (Real.sqrt_le_sqrt cM)
  have model : c30rCornerParamMean (G y.1) κ y₁ y₂ L p (0,e^p,z) ≤ -D/4*e^p := by
    refine H0.trans ?_
    calc
      _= -(κ*L*p*(p+1)/Real.sqrt C)*((z 1)^(p-1)*e^p) := by ring
      _≤ -D*((z 1)^(p-1)*e^p) := mul_le_mul_of_nonneg_right (neg_le_neg rat) (mul_nonneg non.le ea.le)
      _= -(D*e^p)*((z 1)^(p-1)) := by ring
      _≤ -(D*e^p)*(1/4) := mul_le_mul_of_nonpos_left rmin (neg_nonpos.mpr (mul_nonneg D0.le ea.le))
      _=_ := by ring
  have exp : e^p*e^(1-p)=e := by
    rw [←Real.rpow_add e0,show p+(1-p)=1 by ring,Real.rpow_one]
  have eb : K*e≤D/8*e^p := by
    have h : e^(1-p)*(8*(K+1)) < D := (lt_div_iff₀ (by positivity : 0<8*(K+1))).mp esmall
    have HH := mul_lt_mul_of_pos_left h ea
    have HH' : e^p*(e^(1-p)*(8*(K+1)))=e*(8*(K+1)) := by rw [←mul_assoc,exp]
    rw [HH'] at HH
    nlinarith only [HH,e0]
  rw [abs_of_pos e0] at Herr Nerr
  have parity := c30r_zero_scale_true_curvature_changes_sign_under_reversal_of_the_radial_barrier (G y.1) κ y₁ y₂ L p
    (e^p) C h (c30rJointSlice U y.1) os rs (base y hy) t c k hd z (rr _ w) (spac _ w)
  constructor
  · linarith only [model,(abs_le.mp Herr).2,eb]
  · linarith only [model,parity,(abs_le.mp Nerr).1,eb]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_one_end_barrier_price_on_every_parameter_and_physical_angle_of_one_compact_family
