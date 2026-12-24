import integration_tod3.PairedFluxActualSameUnitErnstPRatioFirst

/-! The original same mass and same spherical double charge supply
the weak first Ernst rows on the true normalized harmonic chart. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function RestHarmonic RestNewton Tod4
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000

theorem actual_same_written_Ernst_and_Maxwell_differentiable
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ : ℝ}
    (Q : RestActualNormalizedTwistOnChart C τ) (y : SpaceModel)
    (hy : restTimeWrittenSlice τ y∈V) :
    DifferentiableAt ℝ (fun u=>C.ernst Q.ψ (restTimeWrittenSlice τ u)) y ∧
    DifferentiableAt ℝ (fun u=>C.complexPotential (restTimeWrittenSlice τ u)) y := by
  let z := restTimeWrittenSlice τ y
  have m : DifferentiableAt ℝ (fun u=>C.metric u 0 0) z :=
    ((C.metricSmooth 0 0 z hy).contDiffAt (C.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have a : DifferentiableAt ℝ C.electric z :=
    ((C.electricSmooth z hy).contDiffAt (C.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have b : DifferentiableAt ℝ C.magnetic z :=
    ((C.magneticSmooth z hy).contDiffAt (C.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have ψ : DifferentiableAt ℝ Q.ψ z :=
    ((Q.smooth z hy).contDiffAt (C.isOpen.mem_nhds hy)).differentiableAt (by simp)
  let j := rest_time_written_slice_hasFDerivAt τ y
  have c : DifferentiableAt ℝ (C.ernst Q.ψ) z := by
    unfold RestActualStationaryChart.ernst
    exact (Complex.ofRealCLM.differentiableAt.comp z ((m.neg.sub (a.pow 2)).sub (b.pow 2))).add
      ((Complex.ofRealCLM.differentiableAt.comp z ψ).const_mul Complex.I)
  have f : DifferentiableAt ℝ C.complexPotential z := by
    unfold RestActualStationaryChart.complexPotential
    exact (Complex.ofRealCLM.differentiableAt.comp z a).add
      ((Complex.ofRealCLM.differentiableAt.comp z b).const_mul Complex.I)
  change DifferentiableAt ℝ (C.ernst Q.ψ ∘ restTimeWrittenSlice τ) y ∧
    DifferentiableAt ℝ (C.complexPotential ∘ restTimeWrittenSlice τ) y
  exact ⟨c.comp y j.differentiableAt,f.comp y j.differentiableAt⟩

theorem actual_c30r_ofReal_mul_re (a : ℝ) (z : ℂ) : ((a:ℂ)*z).re=a*z.re := by
  simp [Complex.mul_re]

theorem actual_c30r_ofReal_mul_im (a : ℝ) (z : ℂ) : ((a:ℂ)*z).im=a*z.im := by
  simp [Complex.mul_im]

theorem actual_original_unit_Ernst_same_P_ratio_cartesian_first
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (Q : RestActualNormalizedTwistOnChart C τ)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (M : ℝ) (M₀ : 0<M)
    (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 M))
    (s : ℝ) (hs : S<s) (s₀ : 0<s)
    (x : ℝ→SpaceModel) (rad : ∀ᶠ r in atTop,‖x r‖=r) (i : Ix3) :
    let C₁ := C.toActualMassUnits M M₀
    let T₁ := Q.toActualMassUnits M M₀
    let E := fun y=>C₁.ernst T₁.ψ (restTimeWrittenSlice (τ/M) y)
    let Φ := fun y=>C₁.complexPotential (restTimeWrittenSlice (τ/M) y)
    Tendsto (fun r : ℝ=>(fderiv ℝ (actualWeakErnstP E) (x r)) (endUnitAxis i)-
      (((x r) i/r:ℝ):ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun r : ℝ=>(r:ℂ)*(fderiv ℝ (actualWeakErnstC E Φ) (x r)) (endUnitAxis i))
      atTop (𝓝 0) := by
  intro C₁ T₁ E Φ
  let e := endUnitAxis i
  let β := (((L.coefficient (.inr false)/M : ℝ):ℂ)+
    Complex.I*((L.coefficient (.inr true)/M:ℝ):ℂ))
  have Mass := tendsto_nhds_unique (norm_actual_ADM_same_physical_sphere_mass_limit L tail) adm
  have massCoefficient : L.coefficient (.inl (0,0))=2*M := by linarith only [Mass]
  have J := rest_actual_mass_unit_Ernst_same_first_rows L Q tail M M₀ massCoefficient x rad i
  have V₁ := rest_mass_actual_normalized_chart_has_physical_mass_and_charge_monopoles L Q tail M M₀ adm x rad s hs s₀
  have charges := rest_actual_same_Maxwell_charge_identifies_both_PhysicalMonopoles L tail s hs s₀
  have vE : Tendsto (fun r : ℝ=>(r:ℂ)*(E (x r)-1)) atTop (𝓝 (-2)) := V₁.1
  have vΦ : Tendsto (fun r : ℝ=>(r:ℂ)*Φ (x r)) atTop (𝓝 β) := by
    have βEq : β=((restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation s:ℂ)-
      Complex.I*(restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation s:ℂ))/(M:ℂ) := by
      have qe : restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation s=
        L.coefficient (.inr false) := charges.1
      have qm : restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation s=
        -L.coefficient (.inr true) := charges.2
      rw [qe,qm]
      unfold β
      push_cast
      ring
    rw [βEq]
    exact V₁.2
  have DD : ∀ᶠ r in atTop,DifferentiableAt ℝ E (x r) ∧ DifferentiableAt ℝ Φ (x r) := by
    filter_upwards [rad,eventually_gt_atTop (S/M)] with r hr hR
    have d : restActualMassCoordinateDilation M (restTimeWrittenSlice (τ/M) (x r))∈V := by
      rw [rest_mass_actual_dilation_of_real_slice M τ M₀.ne']
      apply tail
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos M₀,hr]
      exact ((div_lt_iff₀ M₀).mp hR).trans_eq (mul_comm r M)
    exact actual_same_written_Ernst_and_Maxwell_differentiable T₁ (x r) d
  have jE : Tendsto (fun r : ℝ=>(r:ℂ)^2*(fderiv ℝ E (x r)) e-
      2*(((x r) i/r:ℝ):ℂ)) atTop (𝓝 0) := by
    apply actual_complex_tendsto_zero_from_same_real_rows
    · apply J.1.congr'
      filter_upwards [DD] with r d
      change r^2*graphDir e (fun y=>(E y).re) (x r)-2*((x r) i/r)=
        ((r:ℂ)^2*(fderiv ℝ E (x r)) e-2*(((x r) i/r:ℝ):ℂ)).re
      rw [Complex.sub_re,←Complex.ofReal_pow,actual_c30r_ofReal_mul_re,
        (actual_outer_complex_written_direction_projects E (x r) e d.1).1]
      simp [Complex.mul_re]
    · apply J.2.1.congr'
      filter_upwards [DD] with r d
      change r^2*graphDir e (fun y=>(E y).im) (x r)=
        ((r:ℂ)^2*(fderiv ℝ E (x r)) e-2*(((x r) i/r:ℝ):ℂ)).im
      rw [Complex.sub_im,←Complex.ofReal_pow,actual_c30r_ofReal_mul_im,
        (actual_outer_complex_written_direction_projects E (x r) e d.1).2]
      simp [Complex.mul_im]
  have jΦ : Tendsto (fun r : ℝ=>(r:ℂ)^2*(fderiv ℝ Φ (x r)) e+
      β*(((x r) i/r:ℝ):ℂ)) atTop (𝓝 0) := by
    apply actual_complex_tendsto_zero_from_same_real_rows
    · apply J.2.2.1.congr'
      filter_upwards [DD] with r d
      change r^2*graphDir e (fun y=>(Φ y).re) (x r)+(L.coefficient (.inr false)/M)*((x r) i/r)=
        ((r:ℂ)^2*(fderiv ℝ Φ (x r)) e+β*(((x r) i/r:ℝ):ℂ)).re
      rw [Complex.add_re,←Complex.ofReal_pow,actual_c30r_ofReal_mul_re,
        (actual_outer_complex_written_direction_projects Φ (x r) e d.2).1]
      simp [β,Complex.mul_re]
    · apply J.2.2.2.congr'
      filter_upwards [DD] with r d
      change r^2*graphDir e (fun y=>(Φ y).im) (x r)+(L.coefficient (.inr true)/M)*((x r) i/r)=
        ((r:ℂ)^2*(fderiv ℝ Φ (x r)) e+β*(((x r) i/r:ℝ):ℂ)).im
      rw [Complex.add_im,←Complex.ofReal_pow,actual_c30r_ofReal_mul_im,
        (actual_outer_complex_written_direction_projects Φ (x r) e d.2).2]
      simp [β,Complex.mul_im]
  exact actual_outer_P_ratio_cartesian_first_from_same_unit_potentials E Φ x i β rad DD vE vΦ jE jΦ

#print axioms actual_same_written_Ernst_and_Maxwell_differentiable
#print axioms actual_original_unit_Ernst_same_P_ratio_cartesian_first
end
end EMClassification.Tod3.SwitchedFlux