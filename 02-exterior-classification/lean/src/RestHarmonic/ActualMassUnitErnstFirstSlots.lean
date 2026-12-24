import integration_tod3.RestActualErnstFarCartesianSlots
import integration_tod3.RestActualUnitMassNormalizedTwist

/-! Ordinary first jets of the one actual mass-renormalized harmonic
end, before passing to the moving orthonormal graph frame. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Tod4 RestNewton
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000

theorem rest_actual_graphDir_constant_spatial_dilation
    (f : SpaceModel→ℝ) (M : ℝ) (x w : SpaceModel)
    (d : DifferentiableAt ℝ f (M • x)) :
    graphDir w (fun y=>f (M • y)) x=M*graphDir w f (M • x) := by
  have D : HasFDerivAt (fun y : SpaceModel=>M • y) (M • ContinuousLinearMap.id ℝ SpaceModel) x :=
    (hasFDerivAt_id (𝕜:=ℝ) x).const_smul M
  have Q := (d.hasFDerivAt.comp x D).fderiv
  change fderiv ℝ (fun y=>f (M • y)) x=_ at Q
  unfold graphDir
  rw [Q]
  simp

theorem rest_actual_mass_unit_same_cartesian_first_jet_scaling
    (f : SpaceModel→ℝ) (c M : ℝ) (M₀ : 0<M)
    (x : ℝ→SpaceModel) (i : Ix3)
    (diff : ∀ᶠ r in atTop,DifferentiableAt ℝ f (M • x r))
    (s : Tendsto (fun r : ℝ=>r^2*graphDir (endUnitAxis i) f (M • x (r/M))+
      c*((M • x (r/M)) i/r)) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ=>r^2*graphDir (endUnitAxis i) (fun y=>f (M • y)) (x r)+
      (c/M)*((x r) i/r)) atTop (𝓝 0) := by
  have F : Tendsto (fun r : ℝ=>M*r) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (a/M)] with r h
    exact ((div_le_iff₀ M₀).mp h).trans_eq (mul_comm r M)
  have H := (s.comp F).const_mul M⁻¹
  simp only [mul_zero] at H
  apply H.congr'
  filter_upwards [diff,eventually_ge_atTop (1:ℝ)] with r d hr
  have r0 := zero_lt_one.trans_le hr
  rw [rest_actual_graphDir_constant_spatial_dilation _ M _ _ d]
  simp only [comp_apply]
  have exactr : M*r/M=r := by field_simp [M₀.ne']
  rw [exactr]
  have ux : (M • x r) i=M*(x r) i := rfl
  rw [ux]
  field_simp [r0.ne',M₀.ne']

theorem rest_actual_mass_unit_Ernst_same_first_rows
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (Q : RestActualNormalizedTwistOnChart C τ)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (M : ℝ) (M₀ : 0<M) (mass : L.coefficient (.inl (0,0))=2*M)
    (x : ℝ→SpaceModel) (rad : ∀ᶠ r in atTop,‖x r‖=r) (i : Ix3) :
    let C₁ := C.toActualMassUnits M M₀
    let T₁ := Q.toActualMassUnits M M₀
    let E := fun y=>C₁.ernst T₁.ψ (restTimeWrittenSlice (τ/M) y)
    let P := fun y=>C₁.complexPotential (restTimeWrittenSlice (τ/M) y)
    let n := fun r=>(x r) i/r
    Tendsto (fun r=>r^2*graphDir (endUnitAxis i) (fun y=>(E y).re) (x r)-2*n r) atTop (𝓝 0) ∧
    Tendsto (fun r=>r^2*graphDir (endUnitAxis i) (fun y=>(E y).im) (x r)) atTop (𝓝 0) ∧
    Tendsto (fun r=>r^2*graphDir (endUnitAxis i) (fun y=>(P y).re) (x r)+(L.coefficient (.inr false)/M)*n r)
      atTop (𝓝 0) ∧
    Tendsto (fun r=>r^2*graphDir (endUnitAxis i) (fun y=>(P y).im) (x r)+(L.coefficient (.inr true)/M)*n r)
      atTop (𝓝 0) := by
  intro C₁ T₁ E P n
  let x₀ := fun r : ℝ=>M • x (r/M)
  let E₀ := fun y=>C.ernst Q.ψ (restTimeWrittenSlice τ y)
  let P₀ := fun y=>C.complexPotential (restTimeWrittenSlice τ y)
  have sc : Tendsto (fun r : ℝ=>r/M) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (a*M)] with r h
    exact (le_div_iff₀ M₀).mpr h
  have rad₀ : ∀ᶠ r in atTop,‖x₀ r‖=r := by
    filter_upwards [sc.eventually rad] with r hr
    unfold x₀
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos M₀,hr]
    field_simp [M₀.ne']
  have eqE : E=(fun y=>E₀ (M • y)) := by
    funext y
    exact (rest_mass_actual_true_normalized_Ernst_Phi_reads_exact_same_fields Q M M₀
      (restTimeWrittenSlice (τ/M) y)).1.trans (congrArg (C.ernst Q.ψ)
        (rest_mass_actual_dilation_of_real_slice M τ M₀.ne' y))
  have eqP : P=(fun y=>P₀ (M • y)) := by
    funext y
    exact (rest_mass_actual_true_normalized_Ernst_Phi_reads_exact_same_fields Q M M₀
      (restTimeWrittenSlice (τ/M) y)).2.trans (congrArg C.complexPotential
        (rest_mass_actual_dilation_of_real_slice M τ M₀.ne' y))
  have d (r : ℝ) (ry : S<‖M • x r‖) :
      DifferentiableAt ℝ E₀ (M • x r) ∧ DifferentiableAt ℝ P₀ (M • x r) := by
    let y := M • x r
    let z := restTimeWrittenSlice τ y
    have hz : z∈V := tail y ry
    have m (i j : Ix4) : DifferentiableAt ℝ (fun y=>C.metric y i j) z :=
      ((C.metricSmooth i j z hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
    have a : DifferentiableAt ℝ C.electric z :=
      ((C.electricSmooth z hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
    have b : DifferentiableAt ℝ C.magnetic z :=
      ((C.magneticSmooth z hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
    have ψ : DifferentiableAt ℝ Q.ψ z :=
      ((Q.smooth z hz).contDiffAt (C.isOpen.mem_nhds hz)).differentiableAt (by simp)
    let j := rest_time_written_slice_hasFDerivAt τ y
    have c : DifferentiableAt ℝ (C.ernst Q.ψ) z := by
      unfold RestActualStationaryChart.ernst
      exact (Complex.ofRealCLM.differentiableAt.comp z (((m 0 0).neg.sub (a.pow 2)).sub (b.pow 2))).add
        ((Complex.ofRealCLM.differentiableAt.comp z ψ).const_mul Complex.I)
    have f : DifferentiableAt ℝ C.complexPotential z := by
      unfold RestActualStationaryChart.complexPotential
      exact (Complex.ofRealCLM.differentiableAt.comp z a).add
        ((Complex.ofRealCLM.differentiableAt.comp z b).const_mul Complex.I)
    change DifferentiableAt ℝ (C.ernst Q.ψ ∘ restTimeWrittenSlice τ) y ∧
      DifferentiableAt ℝ (C.complexPotential ∘ restTimeWrittenSlice τ) y
    exact ⟨c.comp y j.differentiableAt,f.comp y j.differentiableAt⟩
  have U : ∀ᶠ r in atTop,DifferentiableAt ℝ E₀ (M • x r) ∧ DifferentiableAt ℝ P₀ (M • x r) := by
    filter_upwards [rad,eventually_gt_atTop (S/M)] with r h hr
    apply d r
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos M₀,h]
    exact ((div_lt_iff₀ M₀).mp hr).trans_eq (mul_comm r M)
  have reD {f : SpaceModel→ℂ} {y : SpaceModel} (fD : DifferentiableAt ℝ f y) :
      DifferentiableAt ℝ (fun v=>(f v).re) y := Complex.reCLM.differentiableAt.comp y fD
  have imD {f : SpaceModel→ℂ} {y : SpaceModel} (fD : DifferentiableAt ℝ f y) :
      DifferentiableAt ℝ (fun v=>(f v).im) y := Complex.imCLM.differentiableAt.comp y fD
  obtain ⟨Ere,Eim,Pre,Pim⟩ := rest_actual_original_Ernst_first_slots_on_any_moving_sphere L Q tail x₀ rad₀ i
  have R' : Tendsto (fun r=>r^2*graphDir (endUnitAxis i) (fun y=>(E₀ y).re) (x₀ r)+
      (-L.coefficient (.inl (0,0)))*((x₀ r) i/r)) atTop (𝓝 0) := by
    apply Ere.congr
    intro r
    rw [neg_mul]
    rfl
  have J' : Tendsto (fun r=>r^2*graphDir (endUnitAxis i) (fun y=>(E₀ y).im) (x₀ r)+
      0*((x₀ r) i/r)) atTop (𝓝 0) := by simpa only [zero_mul,add_zero] using Eim
  have er := rest_actual_mass_unit_same_cartesian_first_jet_scaling _ _ M M₀ x i
    (U.mono fun _ h=>reD h.1) R'
  have ei := rest_actual_mass_unit_same_cartesian_first_jet_scaling _ _ M M₀ x i
    (U.mono fun _ h=>imD h.1) J'
  have pr := rest_actual_mass_unit_same_cartesian_first_jet_scaling _ _ M M₀ x i
    (U.mono fun _ h=>reD h.2) Pre
  have pi := rest_actual_mass_unit_same_cartesian_first_jet_scaling _ _ M M₀ x i
    (U.mono fun _ h=>imD h.2) Pim
  rw [mass,show -(2*M)/M= -2 by field_simp [M₀.ne']] at er
  rw [eqE,eqP]
  exact ⟨by simpa only [neg_mul,←sub_eq_add_neg] using er,
    by simpa only [zero_div,zero_mul,add_zero] using ei,pr,pi⟩

#print axioms rest_actual_graphDir_constant_spatial_dilation
#print axioms rest_actual_mass_unit_same_cartesian_first_jet_scaling
#print axioms rest_actual_mass_unit_Ernst_same_first_rows
end
end EMClassification.Tod3.RestHarmonic