import C30RSeatSpin.OriginalPhysicalTheTrueFixedAngleRechartKeepsTheSameZeroTimePositiveCylindricalGramAndItsOriginalDirectionsR2
import C30RSeatSpin.OriginalPhysicalTheSameClockFreeFourDimensionalLimitStaysLorentzianInTheActualFixedAlphaChartR5
import C30RSeatEndsTheGenuineManifoldDriftActionInAnActualAngularChartHasTheSamePhysicalTimeDerivativeAndTheTrueDerivativeOnEveryTransportedTangentColumnR2
import C30RSeatEndsTheTrueHorizontalTimeDirectionOfTheSameExtremeRankOneMetricHasItsStrictNegativeSquareAndItsActualMovingAngularLegForEveryPositiveRadiusR2

/-! The exact original angular turn is nonlinear. Its pure time leg at
zero height must be differentiated, not assumed fixed. It is the native
time leg minus radius times the same original angular drift and is
orthogonal to the pure angular stationary vector in the limiting metric.
The original Ernst rank correction consequently leaves its sign intact. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 C30RSeatEnds StationaryRicci ChartCovariance StationaryTransform
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false

local notation "X" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "P" => (ℝ×(ℝ×Y))

private theorem the_native_four_slot_coordinate_pull_is_evaluation_on_its_actual_jacobian_columns
    (G : Cov2) (f : X→X) (x : X) (hf : DifferentiableAt ℝ f x) (i j : Ix4) :
    actualCoordinatePull f G x i j=
      chartB G (f x) (fderiv ℝ f x (eAxis i)) (fderiv ℝ f x (eAxis j)) := by
  unfold actualCoordinatePull
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply,Matrix.transpose_apply,actual_axis_jacobian f x hf,Finset.sum_mul]
  rw [chartB_eval,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

variable {C : Type*} [TopologicalSpace C] [ChartedSpace Y C] [IsManifold PC ∞ C]

theorem the_actual_fixed_alpha_negative_turn_has_zero_radial_time_column_and_its_exact_original_angular_drift_at_zero_height
    (i : C) (Φ : C×ℝ→C) (W : (x:C)→TangentSpace PC x)
    (sm : ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)
    (zero : ∀x,Φ (x,0)=x) (grp : ∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t))
    (flow : ∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)
    (r : ℝ) (y : Y) (inside : y∈(chartAt Y i).target) :
    let L := actualOriginalFixedAlphaPhaseEquiv
    let z := L (0,r,y)
    let f := actualFixedAlphaOriginalNativeTurn i Φ (-1)
    let w := mfderiv PC PC (chartAt Y i) ((chartAt Y i).symm y) (W ((chartAt Y i).symm y))
    f z=z ∧ DifferentiableAt ℝ f z ∧ fderiv ℝ f z (eAxis 0)=L (1,0,(-r) • w) := by
  intro L z f w
  let e := chartAt Y i
  let ψ := fun q:ℝ×Y=>e (Φ (e.symm q.2,q.1))
  have stay : Φ (e.symm y,0)∈e.source := by rw [zero]; exact e.map_target inside
  obtain ⟨cs,vel,_⟩ :=
    the_true_global_material_angular_flow_in_a_native_chart_has_its_own_physical_velocity_and_the_literal_two_transported_chart_columns
      W Φ sm flow i (0,y) inside stay
  change ContDiffAt ℝ ∞ ψ (0,y) at cs
  change fderiv ℝ ψ (0,y) (1,0)=mfderiv PC PC e (Φ (e.symm y,0)) (W (Φ (e.symm y,0))) at vel
  rw [zero] at vel
  let line := fun t : ℝ=>L (t,r,y)
  let ang := fun t : ℝ=>ψ ((-r)*t,y)
  have a : HasDerivAt (fun t : ℝ=>((-r)*t,y)) (-r,0) 0 :=
    by simpa only [mul_one] using ((hasDerivAt_id' 0).const_mul (-r)).prodMk (hasDerivAt_const (0:ℝ) y)
  have da : HasDerivAt ang ((-r) • w) 0 := by
    have q := (cs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) a (by simp)
    change HasDerivAt ang (fderiv ℝ ψ (0,y) ((-r), (0:Y))) 0 at q
    have scale : ((-r),(0:Y))=(-r) • ((1:ℝ),(0:Y)) := by simp
    rw [scale,map_smul,vel] at q
    exact q
  have e₀ : L (1,0,0)=eAxis 0 := by
    change originalChargedNativePhaseVector (1,0,0)=eAxis 0
    ext k
    fin_cases k <;> simp [originalChargedNativePhaseVector,chargedGaussianAngleInjection,eAxis]
  have dl : HasDerivAt line (eAxis 0) 0 := by
    rw [←e₀]
    exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id' 0).prodMk (hasDerivAt_const (0:ℝ) (r,y)))
  have ofun : (fun t : ℝ=>f (line t))=(fun t : ℝ=>L (t,r,ang t)) := by
    funext t
    change L (actualFixedAlphaOriginalPhaseTurn i Φ (-1) (L.symm (L (t,r,y))))=_
    rw [L.symm_apply_apply]
    simp only [actualFixedAlphaOriginalPhaseTurn,actualFixedAlphaOriginalAngleMotion,ang,ψ,e]
    simp only [neg_mul,one_mul]
  have dfinal : HasDerivAt (fun t : ℝ=>f (line t)) (L (1,0,(-r) • w)) 0 := by
    rw [ofun]
    exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id' 0).prodMk ((hasDerivAt_const (0:ℝ) r).prodMk da))
  obtain ⟨fo,_,fs,_,_,_,_,_,fixed⟩ :=
    the_original_fixed_alpha_room_has_two_actual_smooth_directions_which_move_only_its_own_physical_angle
      i Φ (-1) sm zero grp
  obtain ⟨zo,_,eq,_⟩ := fixed r y inside
  have fd : DifferentiableAt ℝ f z := (fs.contDiffAt (fo.mem_nhds zo)).differentiableAt (by simp)
  have dreal : HasDerivAt (fun t : ℝ=>f (line t)) (fderiv ℝ f z (eAxis 0)) 0 :=
    fd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) dl rfl
  exact ⟨eq,fd,dreal.unique dfinal⟩

theorem the_true_fixed_alpha_zero_time_axis_remains_strictly_timelike_in_its_literal_original_rank_one_metric
    (i : C) (Φ : C×ℝ→C) (W : (x:C)→TangentSpace PC x)
    (sm : ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)
    (zero : ∀x,Φ (x,0)=x) (grp : ∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t))
    (flow : ∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)
    (r : ℝ) (y : Y) (inside : y∈(chartAt Y i).target)
    (G : Cov2) (T : X→X) (U : X→ℂ)
    (γ : Y→L[ℝ]Y→L[ℝ]ℝ) (Γ : ℝ) (gp : 0<Γ) (rp : 0<r) (w y₀ : Y) :
    let L := actualOriginalFixedAlphaPhaseEquiv
    let z := L (0,r,y)
    let f := actualFixedAlphaOriginalNativeTurn i Φ (-1)
    w=mfderiv PC PC (chartAt Y i) ((chartAt Y i).symm y) (W ((chartAt Y i).symm y)) →
    T z=L (0,0,y₀) → U z≠0 →
    (∀j k : Ix4,G z j k=actualNHDegenerateStaticTimeModel γ Γ r w
      (originalLinearPhaseReading (eAxis j)) (originalLinearPhaseReading (eAxis k))) →
    let A := actualCoordinatePull f (fun v=>actualOriginalAmbientRankPrimitives (G v,T v,U v))
    A z 0 0= -(Complex.normSq (U z)*Γ*r^2) ∧ A z 0 0<0 := by
  intro L z f wlaw Tlaw Un rows A
  obtain ⟨fz,fd,df⟩ :=
    the_actual_fixed_alpha_negative_turn_has_zero_radial_time_column_and_its_exact_original_angular_drift_at_zero_height i Φ W sm zero grp flow r y inside
  change f z=z at fz
  change DifferentiableAt ℝ f z at fd
  change fderiv ℝ f z (eAxis 0)=L (1,0,(-r) •
    mfderiv PC PC (chartAt Y i) ((chartAt Y i).symm y) (W ((chartAt Y i).symm y))) at df
  have dc : fderiv ℝ f z (eAxis 0)=L (1,0,(-r) • w) := by rw [df,←wlaw] <;> rfl
  let v := L (1,0,(-r) • w)
  have vx : v.ofLp=originalSharpExtremeTimelikeLine r w := by
    change (originalChargedNativePhaseVector (1,0,(-r) • w)).ofLp=_
    ext j
    fin_cases j <;> simp [originalChargedNativePhaseVector,originalSharpExtremeTimelikeLine,chargedGaussianAngleInjection,eAxis]
  have t0 : (T z).ofLp 0=0 := by
    rw [Tlaw]
    change (originalChargedNativePhaseVector (0,0,y₀)).ofLp 0=0
    simp [originalChargedNativePhaseVector,chargedGaussianAngleInjection,eAxis]
  obtain ⟨col,sq,_⟩ :=
    the_lapse_scaled_time_line_with_its_genuine_negative_angular_drift_has_exact_negative_square_in_the_full_degenerate_Ernst_model γ Γ r w gp rp
  have eqG : G z=(fun j k=>actualNHDegenerateStaticTimeModel γ Γ r w
      (originalLinearPhaseReading (eAxis j)) (originalLinearPhaseReading (eAxis k))) :=
    funext (fun j=>funext (rows j))
  have vcol : G z *ᵥ v.ofLp=fun k=>if k=0 then -(Γ*r^2) else 0 := by
    rw [eqG,vx]
    exact col
  have form (a b : X) : chartB G z a b=frameTwoEval (G z) a.ofLp b.ofLp := by
    rw [chartB_eval]
    simp only [frameTwoEval,Matrix.mulVec,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have vv : chartB G z v v= -(Γ*r^2) := by
    rw [form,eqG,vx]
    exact sq
  have tv : chartB G z (T z) v=0 := by
    rw [form,frameTwoEval,vcol]
    simp [dotProduct,Fin.sum_univ_four,t0]
  let R := nativeOriginalEndCylinderRankForm (chartB G z) (T z) (Complex.normSq (U z))
  let old := fun v=>actualOriginalAmbientRankPrimitives (G v,T v,U v)
  have evalR (a b : X) : chartB old z a b=R a b := by
    have axes (j k : Ix4) : old z j k=R (eAxis j) (eAxis k) := rfl
    rw [chartB_eval]
    conv_rhs => rw [←sum_smul_eAxis a,←sum_smul_eAxis b]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,axes]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have price : A z 0 0= -(Complex.normSq (U z)*Γ*r^2) := by
    change actualCoordinatePull f old z 0 0=_
    rw [the_native_four_slot_coordinate_pull_is_evaluation_on_its_actual_jacobian_columns old f z fd,fz,dc]
    change chartB old z v v=_
    rw [evalR]
    unfold R
    rw [the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression,vv,tv]
    ring
  refine ⟨price,?_⟩
  rw [price]
  exact neg_neg_of_pos (mul_pos (mul_pos (Complex.normSq_pos.mpr Un) gp) (sq_pos_of_pos rp))

#print axioms the_actual_fixed_alpha_negative_turn_has_zero_radial_time_column_and_its_exact_original_angular_drift_at_zero_height
#print axioms the_true_fixed_alpha_zero_time_axis_remains_strictly_timelike_in_its_literal_original_rank_one_metric
end
end EMClassification.Tod3.C30RSeatFlux
