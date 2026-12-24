import integration_tod3.RestActualOriginalLapseOrbitPrices
import integration_tod3.RestActualMassMovingMetric

/-! All quantities in the original maximal graph's mass flux are
read from the same C30R physical metric and the same v_o. This
consumer needs the original maximal graph's end regularity,
not a separate asymptotic solution or independent lapse mass. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford ChartCovariance StationaryRicci Recovery RestNewton
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

def restMassSamePhysicalGraphShift {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (τ : ℝ) (v : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3) : ℝ :=
  normCutSpatialPartial v x i+
    restActualPhysicalOrbitShift C.metric (restTimeWrittenSlice τ x) i

structure RestMassOriginalPhysicalGraphFar {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (τ : ℝ) where
  R : ℝ
  R1 : 1≤R
  v : SpaceModel→ℝ
  N : SpaceModel→ℝ
  h : SpatialCov2
  nSmooth : ContDiffOn ℝ ∞ N (restActualExteriorOpen R)
  hSmooth : ∀ i j,ContDiffOn ℝ ∞ (fun x=>h x i j) (restActualExteriorOpen R)
  detPos : ∀ x∈restActualExteriorOpen R,0<(h x).det
  wSmooth : ∀ i,ContDiffOn ℝ ∞ (fun x=>restMassSamePhysicalGraphShift C τ v x i) (restActualExteriorOpen R)
  wBound : ℝ
  wBound_nonneg : 0≤wBound
  wRates : ∀ x : SpaceModel,R<‖x‖→ ∀ i,
    |restMassSamePhysicalGraphShift C τ v x i|≤wBound/‖x‖ ∧
    ∀ a,|normCutSpatialPartial (fun y=>restMassSamePhysicalGraphShift C τ v y i) x a|≤wBound/‖x‖^2
  sameMetric : ∀ x : SpaceModel,R<‖x‖→ ∀ i j,
    h x i j=(restMassSameWrittenF C τ x)⁻¹*restMassSameWrittenGamma C τ x i j-
      restMassSameWrittenF C τ x*restMassSamePhysicalGraphShift C τ v x i*
        restMassSamePhysicalGraphShift C τ v x j
  sameLapse : ∀ x : SpaceModel,R<‖x‖→
    N x^2=restMassSameWrittenF C τ x/(1-restMassConormalCorrection (restMassSameWrittenF C τ)
      (restMassSameWrittenGamma C τ) (restMassSamePhysicalGraphShift C τ v) x)

theorem rest_mass_one_true_graph_current_continuous_at_spatial_end
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ : ℝ}
    (W : RestMassOriginalPhysicalGraphFar C τ) (i : Ix3) :
    ContinuousOn (restMassNativeLapseDensityCurrent W.h W.N i) (restActualExteriorOpen W.R) := by
  let U := restActualExteriorOpen W.R
  have O := rest_actual_exterior_isOpen W.R
  have D : ContDiffOn ℝ ∞ (fderiv ℝ W.N) U := W.nSmooth.fderiv_of_isOpen O (by simp)
  have j (j : Ix3) : ContDiffOn ℝ ∞ (fun x=>normCutSpatialPartial W.N x j) U :=
    D.clm_apply contDiffOn_const
  have F (i j : Ix3) : ContDiffOn ℝ ∞ (fun y=>(W.h y)⁻¹ i j) U :=
    actualMatrix_inverse_coefficient_contDiffOn U W.h W.hSmooth
      (fun x hx=>(W.detPos x hx).ne') i j
  have R : ContinuousOn (actualHorizontalChartDensity W.h) U :=
    (actualMatrix_det_contDiffOn U W.h W.hSmooth).continuousOn.sqrt
  have G₁ : ContDiffOn ℝ ∞ (fun x=>restMassNativeGradient W.h W.N x i) U := by
    unfold restMassNativeGradient
    exact ContDiffOn.sum (fun k _=>(F i k).mul (j k))
  have G := G₁.continuousOn
  exact R.mul (W.nSmooth.continuousOn.mul G)

theorem rest_mass_one_true_graph_native_conormal_has_far_price
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖→ restTimeWrittenSlice τ x∈V)
    (W : RestMassOriginalPhysicalGraphFar C τ) :
    let q := restMassConormalCorrection (restMassSameWrittenF C τ)
      (restMassSameWrittenGamma C τ) (restMassSamePhysicalGraphShift C τ W.v)
    ∃ R B : ℝ, W.R≤R ∧ 0≤B ∧ ∀ x : SpaceModel,R<‖x‖→
      DifferentiableAt ℝ q x ∧ |q x|≤B/‖x‖^2 ∧
      ∀ i : Ix3,|normCutSpatialPartial q x i|≤B/‖x‖^3 := by
  let f := restMassSameWrittenF C τ
  let γ := restMassSameWrittenGamma C τ
  let w := restMassSamePhysicalGraphShift C τ W.v
  let q := restMassConormalCorrection f γ w
  obtain ⟨R,A,B,R1,A0,B0,T⟩ := rest_mass_original_f_gamma_global_first_prices L tail
  let K := 45*A^2*B*W.wBound^2
  have D0 := W.wBound_nonneg
  have K0 : 0≤K := by unfold K; positivity
  refine ⟨max R W.R,K,le_max_right _ _,K0,?_⟩
  intro x hx
  have xR : R<‖x‖ := (le_max_left _ _).trans_lt hx
  have xW : W.R<‖x‖ := (le_max_right _ _).trans_lt hx
  have O := rest_actual_exterior_isOpen W.R
  obtain ⟨fD,F,DF,G⟩ := T x xR
  have wD (i : Ix3) : DifferentiableAt ℝ (fun y=>w y i) x :=
    (((W.wSmooth i) x xW).contDiffAt (O.mem_nhds xW)).differentiableAt (by simp)
  have K₁ (a : Ix3) :=
    rest_actual_graph_conormal_prices_from_true_first_jets f γ w x a ‖x‖ A B W.wBound
      (R1.trans xR.le) A0 B0 D0 fD (fun i j=>(G i j).1) wD F (DF a)
      (fun i j=>(G i j).2.1) (fun i j=>(G i j).2.2 a)
      (fun i=>(W.wRates x xW i).1) (fun i=>(W.wRates x xW i).2 a)
  have K₂ : 9*A^2*B*W.wBound^2≤K := by
    unfold K
    have H := mul_nonneg (show 0≤A^2*B by positivity) (sq_nonneg W.wBound)
    nlinarith only [H]
  refine ⟨?_,(K₁ 0).1.trans (div_le_div_of_nonneg_right K₂ (sq_nonneg _)),fun a=>(K₁ a).2⟩
  unfold restMassConormalCorrection
  exact DifferentiableAt.fun_sum (fun i (_ : i∈Finset.univ)=>
    DifferentiableAt.fun_sum (fun j (_ : j∈Finset.univ)=>
      (((fD.pow 2).mul (G i j).1).mul (wD i)).mul (wD j)))

theorem rest_mass_one_true_graph_actual_outer_flux_is_same_ADM
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖→ restTimeWrittenSlice τ x∈V)
    (M : ℝ) (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 M))
    (W : RestMassOriginalPhysicalGraphFar C τ) :
    Tendsto (fun r=>restActualExteriorAngularFlux (restMassNativeLapseDensityCurrent W.h W.N) r)
      atTop (𝓝 (4*Real.pi*M)) := by
  let f := restMassSameWrittenF C τ
  let γ := restMassSameWrittenGamma C τ
  let w := restMassSamePhysicalGraphShift C τ W.v
  let q := restMassConormalCorrection f γ w
  obtain ⟨R,B,RW,B0,E⟩ := rest_mass_one_true_graph_native_conormal_has_far_price L tail W
  refine rest_mass_native_angular_integral_is_fourPi_same_mass W.h W.N M ?_
    ⟨W.R,rest_mass_one_true_graph_current_continuous_at_spatial_end W⟩
  intro n
  let x := fun r=>restActualFarSpherePoint r (n r)
  have radii : ∀ᶠ r in atTop,‖x r‖=r := (eventually_ge_atTop (0:ℝ)).mono
    (fun r hr=>rest_actual_farSpherePoint_norm r hr (n r))
  obtain ⟨Lf,Ldf⟩ := rest_mass_same_original_f_moving_sphere_both_limits L tail M adm n
  have w0 (i : Ix3) : Tendsto (fun r=>w (x r) i) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have B := tendsto_inv_atTop_zero.const_mul W.wBound
    rw [mul_zero] at B
    refine squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ B
    filter_upwards [radii,eventually_gt_atTop W.R] with r hr hW
    rw [sub_zero,Real.norm_eq_abs]
    simpa only [hr,div_eq_mul_inv] using (W.wRates (x r) (hr.symm ▸ hW) i).1
  have h1 (i j : Ix3) :
      Tendsto (fun r=>W.h (x r) i j) atTop (𝓝 ((1:Matrix Ix3 Ix3 ℝ) i j)) := by
    have A := rest_mass_same_original_gamma_moves_to_Euclidean L n i j
    have T := ((Lf.inv₀ one_ne_zero).mul A).sub ((Lf.mul (w0 i)).mul (w0 j))
    simp only [inv_one,one_mul,mul_zero,sub_zero] at T
    apply T.congr'
    filter_upwards [radii,eventually_gt_atTop W.R] with r hr hW
    exact (W.sameMetric (x r) (hr.symm ▸ hW) i j).symm
  obtain ⟨Hinv,Hρ⟩ := rest_mass_native_matrix_ray_inverse_density atTop (fun r=>W.h (x r)) h1
  have Q0 : Tendsto (fun r=>q (x r)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have U := (tendsto_inv_atTop_zero.pow 2).const_mul B
    rw [zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] at U
    refine squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ U
    filter_upwards [radii,eventually_gt_atTop R] with r hr hR
    rw [sub_zero,Real.norm_eq_abs,inv_pow,←div_eq_mul_inv]
    simpa only [hr] using (E (x r) (hr.symm ▸ hR)).2.1
  have DQ (i : Ix3) : Tendsto (fun r=>r^2*normCutSpatialPartial q (x r) i) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have U := tendsto_inv_atTop_zero.const_mul B
    rw [mul_zero] at U
    refine squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ U
    filter_upwards [radii,eventually_gt_atTop R,eventually_gt_atTop (0:ℝ)] with r hr hR hp
    have d := (E (x r) (hr.symm ▸ hR)).2.2 i
    rw [hr] at d
    rw [sub_zero,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left d (sq_nonneg _)).trans_eq (by field_simp [hp.ne'])
  have Q1 : Tendsto (fun r=>1-q (x r)) atTop (𝓝 1) := by
    simpa only [sub_zero] using Q0.const_sub 1
  have Qn : ∀ᶠ r in atTop,1-q (x r)≠0 := Q1.eventually
    (isClosed_singleton.isOpen_compl.mem_nhds (show (1:ℝ)∉({0}:Set ℝ) by norm_num))
  apply rest_mass_native_weighted_lapse_moving_angular_limit W.h W.N n M Hρ Hinv
  intro i
  apply rest_mass_native_lapse_direction_at_moving_sphere W.N f q n i M ?_ Lf Q0 (DQ i) (Ldf i)
  filter_upwards [eventually_gt_atTop R,eventually_gt_atTop S,radii,Qn] with r hR hS hr hq
  have xR : R<‖x r‖ := hr.symm ▸ hR
  have xW : W.R<‖x r‖ := RW.trans_lt xR
  have O := rest_actual_exterior_isOpen W.R
  have fD := (rest_mass_same_written_f_and_first_derivative C τ (x r) (tail _ (hr.symm ▸ hS))).1
  have nD := ((W.nSmooth (x r) xW).contDiffAt (O.mem_nhds xW)).differentiableAt (by simp)
  have ev : ∀ᶠ y in 𝓝 (x r),W.R<‖y‖ := O.mem_nhds xW
  exact rest_actual_original_graph_conormal_direction W.N f q (x r) i nD fD (E _ xR).1 hq
    (ev.mono (fun y hy=>W.sameLapse y hy))

#print axioms rest_mass_one_true_graph_current_continuous_at_spatial_end
#print axioms rest_mass_one_true_graph_native_conormal_has_far_price
#print axioms rest_mass_one_true_graph_actual_outer_flux_is_same_ADM
end
end EMClassification.Tod3.RestHarmonic
