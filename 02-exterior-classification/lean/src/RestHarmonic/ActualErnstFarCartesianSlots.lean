import integration_tod3.RestActualPhysicalErnstEndRead
import integration_tod3.RestActualOriginalCriticalMass

/-! The true harmonic-chart Newton coefficients also determine the first
Ernst and Maxwell rows on any moving sphere. The angular point can vary
with r; the remainders tend to zero without choosing a limiting angle. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Tod4 RestNewton Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000

theorem rest_actual_log_over_radius_zero :
    Tendsto (fun r : ℝ=>(1+Real.log r)/r) atTop (𝓝 0) := by
  apply (actual_rest_affine_log_over_radius_zero (1+Real.log 2) 1).congr'
  filter_upwards [eventually_ge_atTop (2:ℝ)] with r hr
  have h : 0<r := by linarith only [hr]
  have E : Real.log r=Real.log (r/2)+Real.log 2 := by
    rw [←Real.log_mul (half_pos h).ne' (by norm_num : (2:ℝ)≠0)]
    congr 1
    ring
  rw [E]
  ring

theorem rest_actual_scaled_first_log_error_vanishes (d : ℝ→ℝ) (K : ℝ)
    (h : ∀ᶠ r in atTop,|d r|≤K*((1+Real.log r)/r^3)) :
    Tendsto (fun r=>r^2*d r) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have W := rest_actual_log_over_radius_zero.const_mul K
  simp only [mul_zero] at W
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ W
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with r p hr
  have rp : 0<r := zero_lt_one.trans_le hr
  rw [sub_zero,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg r)]
  refine (mul_le_mul_of_nonneg_left p (sq_nonneg r)).trans_eq ?_
  field_simp [rp.ne']

theorem rest_actual_quadratic_jet_vanishes_at_same_radius
    (a d n : ℝ→ℝ) (μ : ℝ)
    (aL : Tendsto (fun r=>r*a r) atTop (𝓝 μ))
    (dL : Tendsto (fun r=>r^2*d r+μ*n r) atTop (𝓝 0))
    (nb : ∀ᶠ r in atTop,|n r|≤1) :
    Tendsto (fun r=>r^2*(2*a r*d r)) atTop (𝓝 0) := by
  have Z : Tendsto (fun r : ℝ=>r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have a0 : Tendsto a atTop (𝓝 0) := by
    have a' := aL.mul Z
    simp only [mul_zero] at a'
    apply a'.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    field_simp [(zero_lt_one.trans_le hr).ne']
  have an : Tendsto (fun r=>a r*n r) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have aa := continuous_abs.continuousAt.tendsto.comp a0
    simp only [abs_zero] at aa
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ aa
    filter_upwards [nb] with r h
    rw [sub_zero,Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  have H := ((a0.mul dL).sub (an.const_mul μ)).const_mul (2:ℝ)
  simp only [mul_zero,sub_zero] at H
  exact H.congr (fun _=>by ring)

theorem rest_actual_original_Ernst_first_slots_on_any_moving_sphere
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (Q : RestActualNormalizedTwistOnChart C τ)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (x : ℝ→SpaceModel) (rad : ∀ᶠ r in atTop,‖x r‖=r) (i : Ix3) :
    let μ := L.coefficient
    let A := fun y=>C.ernst Q.ψ (restTimeWrittenSlice τ y)
    let Φ := fun y=>C.complexPotential (restTimeWrittenSlice τ y)
    let e := endUnitAxis i
    let n := fun r=>(x r) i/r
    Tendsto (fun r=>r^2*graphDir e (fun y=>(A y).re) (x r)-μ (.inl (0,0))*n r) atTop (𝓝 0) ∧
    Tendsto (fun r=>r^2*graphDir e (fun y=>(A y).im) (x r)) atTop (𝓝 0) ∧
    Tendsto (fun r=>r^2*graphDir e (fun y=>(Φ y).re) (x r)+μ (.inr false)*n r) atTop (𝓝 0) ∧
    Tendsto (fun r=>r^2*graphDir e (fun y=>(Φ y).im) (x r)+μ (.inr true)*n r) atTop (𝓝 0) := by
  intro μ A Φ e n
  let g := C.state τ (.inl (0,0))
  let a := C.state τ (.inr false)
  let b := C.state τ (.inr true)
  let Ψ := fun y=>Q.ψ (restTimeWrittenSlice τ y)
  have nB : ∀ᶠ r in atTop,|n r|≤1 := by
    filter_upwards [rad,eventually_ge_atTop (1:ℝ)] with r hr r1
    have p := zero_lt_one.trans_le r1
    unfold n
    rw [abs_div,abs_of_pos p,div_le_iff₀ p,one_mul]
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (x r) i).trans_eq hr
  have aJ := rest_actual_original_critical_read_on_any_moving_sphere L (.inr false) x rad
  have bJ := rest_actual_original_critical_read_on_any_moving_sphere L (.inr true) x rad
  have G := ((rest_actual_original_critical_read_on_any_moving_sphere L (.inl (0,0)) x rad).2 i).neg
  simp only [neg_zero] at G
  have As := rest_actual_quadratic_jet_vanishes_at_same_radius (a ∘ x) (fun r=>graphDir e a (x r))
    n (μ (.inr false)) aJ.1 (aJ.2 i) nB
  have Bs := rest_actual_quadratic_jet_vanishes_at_same_radius (b ∘ x) (fun r=>graphDir e b (x r))
    n (μ (.inr true)) bJ.1 (bJ.2 i) nB
  have Ar := (G.sub As).sub Bs
  simp only [sub_zero] at Ar
  have Ar' : Tendsto (fun r=>r^2*graphDir e (fun y=>(A y).re) (x r)-μ (.inl (0,0))*n r)
      atTop (𝓝 0) := by
    apply Ar.congr'
    filter_upwards [rad,eventually_gt_atTop S] with r hr rS
    let y := x r
    let z := restTimeWrittenSlice τ y
    have zy : z∈V := tail y (hr.symm▸rS)
    have s (k : RestPhysicalComponent) : DifferentiableAt ℝ (C.state τ k) y := by
      cases k with
      | inl j =>
        exact ((((C.metricSmooth j.1 j.2 z zy).contDiffAt (C.isOpen.mem_nhds zy)).differentiableAt
          (by simp)).comp y (rest_time_written_slice_hasFDerivAt τ y).differentiableAt).sub_const _
      | inr m =>
        exact (((rest_actual_stationary_potential_smooth C m z zy).contDiffAt
          (C.isOpen.mem_nhds zy)).differentiableAt
          (by simp)).comp y (rest_time_written_slice_hasFDerivAt τ y).differentiableAt
    have eq : (fun v=>(A v).re)=(fun v=> (1-g v)-(a v)^2-(b v)^2) := by
      funext v
      unfold A RestActualStationaryChart.ernst
      simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,
        zero_mul,mul_zero,sub_zero,add_zero]
      simp [g,a,b,RestActualStationaryChart.state,RestActualStationaryChart.potential,
        originalRestFlatMetric,Matrix.diagonal_apply]
    have H := ((((s (.inl (0,0))).hasFDerivAt.const_sub (1:ℝ)).sub
      ((s (.inr false)).hasFDerivAt.pow 2)).sub ((s (.inr true)).hasFDerivAt.pow 2)).fderiv
    have D : graphDir e (fun v=>(A v).re) y=
        -graphDir e g y-2*a y*graphDir e a y-2*b y*graphDir e b y := by
      unfold graphDir
      change fderiv ℝ (fun v=>1-g v-(a v)^2-(b v)^2) y=_ at H
      rw [eq,H]
      simp [g,a,b]
    change -(r^2*graphDir e g y+μ (.inl (0,0))*n r)-
       r^2*(2*a y*graphDir e a y)-r^2*(2*b y*graphDir e b y)=_
    rw [D]
    ring
  obtain ⟨R,R₁,K,_K₀,H⟩ := rest_actual_same_end_corrected_twist_d_log L tail
  have Q' : Tendsto (fun r=>r^2*graphDir e Ψ (x r)) atTop (𝓝 0) := by
    apply rest_actual_scaled_first_log_error_vanishes _ K
    filter_upwards [rad,eventually_gt_atTop R,eventually_gt_atTop S] with r er hR rS
    let y := x r
    let z := restTimeWrittenSlice τ y
    have zy : z∈V := tail y (er.symm▸rS)
    have d : DifferentiableAt ℝ Q.ψ z :=
      ((Q.smooth z zy).contDiffAt (C.isOpen.mem_nhds zy)).differentiableAt (by simp)
    change |graphDir (endUnitAxis i) (fun y=>Q.ψ (restTimeWrittenSlice τ y)) y|≤_
    rw [rest_actual_on_same_slice_spatial_derivative _ τ y d i,Q.sameDifferential z zy i]
    have E := H y (er.symm▸hR) i
    rwa [er] at E
  have Qeq : (fun y=>(A y).im)=Ψ := by
    funext y
    unfold A Ψ RestActualStationaryChart.ernst
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
      zero_mul,one_mul,Complex.ofReal_re,zero_add]
  have aeq : (fun y=>(Φ y).re)=a := by
    funext y
    simp [Φ,a,RestActualStationaryChart.complexPotential,RestActualStationaryChart.state,
      RestActualStationaryChart.potential]
  have beq : (fun y=>(Φ y).im)=b := by
    funext y
    simp [Φ,b,RestActualStationaryChart.complexPotential,RestActualStationaryChart.state,
      RestActualStationaryChart.potential]
  rw [Qeq,aeq,beq]
  exact ⟨Ar',Q',aJ.2 i,bJ.2 i⟩

#print axioms rest_actual_log_over_radius_zero
#print axioms rest_actual_scaled_first_log_error_vanishes
#print axioms rest_actual_quadratic_jet_vanishes_at_same_radius
#print axioms rest_actual_original_Ernst_first_slots_on_any_moving_sphere
end
end EMClassification.Tod3.RestHarmonic