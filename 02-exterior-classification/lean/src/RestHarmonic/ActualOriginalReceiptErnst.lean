import integration_tod3.RestActualOriginalReceiptTwistDerivative
import integration_tod3.RestActualPhysicalErnstEndRead

/-! Integration of the actual transported original twist on the same
critical C30R harmonic chart. It gives a uniform log remainder and
the original physical Ernst/Maxwell monopoles from this one input. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 RestNewton Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem rest_mass_actual_original_receipt_uniform_twist_log_far
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ) :
    let ψ := restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    ∃ R,∃ K≥0,∀ y : SpaceModel,R≤‖y‖→
      |ψ (restTimeWrittenSlice τ y)|≤K*restActualTwistRadialPrimitive ‖y‖ := by
  intro ψ
  let C := D.A.toPhysicalChart
  obtain ⟨R,R1,K,K0,H₀⟩ := rest_actual_same_end_corrected_twist_d_log D.critical D.cutDomain
  let T := max (max D.cutRadius D.productRadius) R+1
  have RT : R<T := (le_max_right _ _).trans_lt (lt_add_one _)
  have PT : D.productRadius<T :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have T1 : 1≤T := R1.trans RT.le
  refine ⟨T,3*K,by positivity,?_⟩
  intro y hy
  let r := ‖y‖
  have r0 : 0<r := zero_lt_one.trans_le (T1.trans hy)
  let n := r⁻¹ • y
  have n1 : ‖n‖=1 := by
    unfold n
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr r0)]
    exact inv_mul_cancel₀ r0.ne'
  have normRn (t : ℝ) (ht : 0≤t) : ‖t • n‖=t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,n1,mul_one]
  have Rn (t : ℝ) (ht : T≤t) : ‖t • n‖=t :=
    normRn t (zero_le_one.trans (T1.trans ht))
  have der (t : ℝ) (ht : T≤t) :
      HasFDerivAt ψ (chartB (restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation)
        (restTimeWrittenSlice τ (t • n)) (eAxis 0)) (restTimeWrittenSlice τ (t • n)) := by
    obtain ⟨Hv,fr,Fl,_⟩ := D.simultaneousCut (t • n) (by rw [Rn t ht]; exact PT.trans_le ht)
    exact rest_mass_actual_original_receipt_twist_derivative_same_harmonic_field H τ D _ Hv fr Fl
  have dψ (t : ℝ) (ht : T≤t) :
      DifferentiableAt ℝ ψ (restTimeWrittenSlice τ (t • n)) := (der t ht).differentiableAt
  have Dψ (t : ℝ) (ht : T≤t) (i : Ix3) :
      |chartPartial ψ (restTimeWrittenSlice τ (t • n)) i.succ|≤K*((1+Real.log t)/t^3) := by
    let z := restTimeWrittenSlice τ (t • n)
    have Hz : z∈D.V := (D.simultaneousCut (t • n) (by rw [Rn t ht];exact PT.trans_le ht)).1
    have E := H₀ (t • n) (by rw [Rn t ht];exact RT.trans_le ht) i
    rw [Rn t ht] at E
    change |chartPartial ψ z i.succ|≤_
    rw [chartPartial,(der t ht).fderiv,chartB_axes,
      ←rest_mass_actual_written_twist_is_corrected_Komar_time_row C z Hz]
    exact E
  have lim : Tendsto (fun t : ℝ=>ψ (restTimeWrittenSlice τ (t • n))) atTop (𝓝 0) :=
    D.twistNormalized τ (fun t=>t • n)
      ((eventually_ge_atTop (0:ℝ)).mono (fun t ht=>normRn t ht))
  have W := rest_actual_radial_line_from_same_written_twist ψ τ n n1 T K T1 K0 dψ Dψ lim r hy
  have E : r • n=y := by unfold n; rw [smul_smul,mul_inv_cancel₀ r0.ne',one_smul]
  rwa [E] at W

theorem rest_mass_actual_original_receipt_same_Ernst_and_Maxwell_monopoles
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (x : ℝ→SpaceModel) (rad : ∀ᶠ r in atTop,‖x r‖=r) :
    let C := D.A.toPhysicalChart
    let ψ := restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let z := fun r=>restTimeWrittenSlice τ (x r)
    let L := D.critical
    Tendsto (fun r : ℝ=>(r:ℂ)*(C.ernst ψ (z r)-1)) atTop (𝓝 (-(L.coefficient (.inl (0,0)):ℂ))) ∧
    Tendsto (fun r : ℝ=>(r:ℂ)*C.complexPotential (z r)) atTop
      (𝓝 ((L.coefficient (.inr false):ℂ)+Complex.I*(L.coefficient (.inr true):ℂ))) := by
  intro C ψ z L
  have R := (rest_actual_original_critical_read_on_any_moving_sphere L (.inl (0,0)) x rad).1.neg
  have G : Tendsto (fun r=>r*((-C.metric (z r) 0 0)-1)) atTop (𝓝 (-L.coefficient (.inl (0,0)))) := by
    apply R.congr
    intro t
    change -(t*(C.metric (z t) 0 0-originalRestFlatMetric 0 0))=_
    norm_num [originalRestFlatMetric,Matrix.diagonal_apply]
    ring
  have U := (rest_actual_original_critical_read_on_any_moving_sphere L (.inr false) x rad).1
  have B := (rest_actual_original_critical_read_on_any_moving_sphere L (.inr true) x rad).1
  obtain ⟨T,K,_,price⟩ := rest_mass_actual_original_receipt_uniform_twist_log_far H τ D
  have P : Tendsto (fun r : ℝ=>r*ψ (z r)) atTop (𝓝 0) := by
    apply rest_actual_radius_times_normalized_twist_zero _ K
    filter_upwards [rad,eventually_ge_atTop T] with r er hr
    have E := price (x r) (er.symm ▸ hr)
    rwa [er] at E
  exact rest_actual_true_Ernst_monopole_from_same_component_limits
    (fun r=> -C.metric (z r) 0 0) (fun r=>C.electric (z r)) (fun r=>C.magnetic (z r))
    (fun r=>ψ (z r)) (L.coefficient (.inl (0,0))) (L.coefficient (.inr false))
    (L.coefficient (.inr true)) G U B P

#print axioms rest_mass_actual_original_receipt_uniform_twist_log_far
#print axioms rest_mass_actual_original_receipt_same_Ernst_and_Maxwell_monopoles
end
end EMClassification.Tod3.RestHarmonic
