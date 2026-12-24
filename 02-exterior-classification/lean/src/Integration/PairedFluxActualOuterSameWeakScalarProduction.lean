import integration_tod3.PairedFluxActualOriginalMassChargeErnstSupply
import integration_tod3.PairedFluxActualExactWeakErnstRealRows

/-! The first asymptotic E₊ inputs are produced by the original
same mass/charge normalization. The four functions and m are
the literal C30R stationary-action scalars, not free jet fields. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function RestHarmonic RestNewton Tod4 SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

theorem actual_outer_original_same_mass_weak_real_scalar_rows
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (Q : RestActualNormalizedTwistOnChart C τ)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (mass : ℝ) (M₀ : 0<mass)
    (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 mass))
    (s : ℝ) (hs : S<s) (s₀ : 0<s)
    (x : ℝ→SpaceModel) (rad : ∀ᶠ r in atTop,‖x r‖=r) :
    let Cu := C.toActualMassUnits mass M₀
    let Qu := Q.toActualMassUnits mass M₀
    let E := fun y=>Cu.ernst Qu.ψ (restTimeWrittenSlice (τ/mass) y)
    let Φ := fun y=>Cu.complexPotential (restTimeWrittenSlice (τ/mass) y)
    let β := (((restActualPhysicalOrientedFarSphericalAverage (C.twoForm true) τ C.orientation s:ℝ):ℂ)-
      Complex.I*((restActualPhysicalOrientedFarSphericalAverage (C.twoForm false) τ C.orientation s:ℝ):ℂ))/(mass:ℂ)
    let P := fun y=>(actualWeakErnstP E y).re
    let b := fun y=> -(actualWeakErnstP E y).im
    let a := fun y=>(actualWeakErnstC E Φ y).re
    let j := fun y=>(actualWeakErnstC E Φ y).im
    let m := fun y=>P y+1-((a y)^2+(j y)^2)/2
    (∀ i,Tendsto (fun r=>graphDir (endUnitAxis i) P (x r)-(x r) i/r) atTop (𝓝 0) ∧
      Tendsto (fun r=>graphDir (endUnitAxis i) b (x r)) atTop (𝓝 0) ∧
      Tendsto (fun r=>graphDir (endUnitAxis i) a (x r)) atTop (𝓝 0) ∧
      Tendsto (fun r=>graphDir (endUnitAxis i) j (x r)) atTop (𝓝 0)) ∧
    Tendsto (a ∘ x) atTop (𝓝 β.re) ∧ Tendsto (j ∘ x) atTop (𝓝 β.im) ∧
    Tendsto (fun r=>P (x r)/r) atTop (𝓝 1) ∧ Tendsto (fun r=>m (x r)/r) atTop (𝓝 1) ∧
    Tendsto (fun r=>b (x r)/m (x r)) atTop (𝓝 0) := by
  intro Cu Qu E Φ β P b a j m
  have values := rest_mass_actual_normalized_chart_has_physical_mass_and_charge_monopoles L Q tail mass M₀ adm x rad s hs s₀
  have vE : Tendsto (fun r : ℝ=>(r:ℂ)*(E (x r)-1)) atTop (𝓝 (-2)) := values.1
  have vΦ : Tendsto (fun r : ℝ=>(r:ℂ)*Φ (x r)) atTop (𝓝 β) := values.2
  have U := vE.const_mul (-1/2:ℂ)
  rw [show (-1/2:ℂ)*(-2)=1 by norm_num] at U
  have Uv : Tendsto (fun r : ℝ=>(r:ℂ)*actualWeakErnstU E (x r)) atTop (𝓝 1) := by
    exact U.congr (fun r=>by unfold actualWeakErnstU; ring)
  have U₀ : ∀ᶠ r in atTop,actualWeakErnstU E (x r)≠0 :=
    (Uv.eventually_ne (one_ne_zero : (1:ℂ)≠0)).mono (fun _ ne=>right_ne_zero_of_mul ne)
  have dif : ∀ᶠ r in atTop,DifferentiableAt ℝ E (x r) ∧ DifferentiableAt ℝ Φ (x r) := by
    filter_upwards [rad,eventually_gt_atTop (S/mass)] with r hr hR
    have d : restActualMassCoordinateDilation mass (restTimeWrittenSlice (τ/mass) (x r))∈V := by
      rw [rest_mass_actual_dilation_of_real_slice mass τ M₀.ne']
      apply tail
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos M₀,hr]
      exact ((div_lt_iff₀ M₀).mp hR).trans_eq (mul_comm r mass)
    exact actual_same_written_Ernst_and_Maxwell_differentiable Qu (x r) d
  have J (i : Ix3) := actual_original_unit_Ernst_same_P_ratio_cartesian_first L Q tail mass M₀ adm s hs s₀ x rad i
  have vals := actual_outer_same_weak_Ernst_values E Φ x id β vE vΦ
    (show Tendsto (fun r : ℝ=>id r/r) atTop (𝓝 1) by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
      exact (div_self (zero_lt_one.trans_le hr).ne').symm)
  have ar : Tendsto (a ∘ x) atTop (𝓝 β.re) := Complex.continuous_re.continuousAt.tendsto.comp vals.1
  have jr : Tendsto (j ∘ x) atTop (𝓝 β.im) := Complex.continuous_im.continuousAt.tendsto.comp vals.1
  have p : Tendsto (fun r=>P (x r)/r) atTop (𝓝 1) := vals.2.1
  have mr : Tendsto (fun r=>m (x r)/r) atTop (𝓝 1) := by
    have C' := ((ar.pow 2).add (jr.pow 2)).div_const 2
    have B := C'.const_sub (1:ℝ)
    have i := tendsto_inv_atTop_zero (𝕜:=ℝ)
    have T := p.add (B.mul i)
    simp only [mul_zero,add_zero] at T
    apply T.congr
    intro r
    change P (x r)/r+(1-((a (x r))^2+(j (x r))^2)/2)*r⁻¹=m (x r)/r
    unfold m
    rw [div_eq_mul_inv,div_eq_mul_inv]
    ring
  exact ⟨fun i=>actual_outer_P_b_a_j_first_from_same_complex_chart E Φ x i dif U₀ (J i).1 (J i).2,
    ar,jr,p,mr,(actual_outer_same_weak_Ernst_values E Φ x (m ∘ x) β vE vΦ mr).2.2⟩

#print axioms actual_outer_original_same_mass_weak_real_scalar_rows
end
end EMClassification.Tod3.SwitchedFlux