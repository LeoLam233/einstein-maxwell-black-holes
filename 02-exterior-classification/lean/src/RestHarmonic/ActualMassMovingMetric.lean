import integration_tod3.RestActualOriginalLapseOrbitJets

/-! The lapse and its outward metric read use the original
f=−g(T,T) and the same ADM monopole from W. The convergence
is on any moving true sphere, not on selected rays only. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford ChartCovariance StationaryRicci Recovery RestNewton
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_mass_native_matrix_ray_inverse_density
    {α : Type*} (l : Filter α) (H : α→Matrix Ix3 Ix3 ℝ)
    (G : ∀ i j : Ix3,Tendsto (fun z=>H z i j) l (𝓝 ((1:Matrix Ix3 Ix3 ℝ) i j))) :
    (∀ i j : Ix3,Tendsto (fun z=>(H z)⁻¹ i j) l (𝓝 ((1:Matrix Ix3 Ix3 ℝ) i j))) ∧
    Tendsto (fun z=>Real.sqrt (H z).det) l (𝓝 1) := by
  let η : Matrix Ix3 Ix3 ℝ := 1
  have H₁ : Tendsto H l (𝓝 η) := tendsto_pi_nhds.2 fun i=>tendsto_pi_nhds.2 fun j=>G i j
  have Cdet : Continuous (Matrix.det : Matrix Ix3 Ix3 ℝ→ℝ) := by
    change Continuous (fun p : Matrix Ix3 Ix3 ℝ=>p.det)
    simp only [Matrix.det_apply']
    fun_prop
  have D : Tendsto (fun z=>(H z).det) l (𝓝 η.det) := Cdet.continuousAt.tendsto.comp H₁
  have I : Tendsto (fun z=>(H z).det⁻¹) l (𝓝 η.det⁻¹) := D.inv₀ (by simp [η])
  constructor
  · intro i j
    let N := fun z=>(H z).updateRow j (Pi.single i 1)
    let M := η.updateRow j (Pi.single i 1)
    have NH : Tendsto N l (𝓝 M) := by
      apply tendsto_pi_nhds.2
      intro a
      apply tendsto_pi_nhds.2
      intro b
      by_cases e : a=j
      · simp only [N,M,Matrix.updateRow_apply,e,ite_true]
        exact tendsto_const_nhds
      · simpa only [N,M,Matrix.updateRow_apply,e,ite_false] using G a b
    have J : Tendsto (fun z=>(N z).det) l (𝓝 M.det) := Cdet.continuousAt.tendsto.comp NH
    have point (Z : Matrix Ix3 Ix3 ℝ) :
        Z⁻¹ i j=Z.det⁻¹*(Z.updateRow j (Pi.single i 1)).det := by
      rw [Matrix.inv_def,Ring.inverse_eq_inv]
      change Z.det⁻¹*Z.adjugate i j=_
      rw [Matrix.adjugate_apply]
    have hη : η⁻¹=η := by
      apply Matrix.inv_eq_left_inv
      simp [η]
    have E : η i j=η.det⁻¹*M.det := by
      have P := point η
      rw [hη] at P
      exact P
    change Tendsto (fun z=>(H z)⁻¹ i j) l (𝓝 (η i j))
    rw [E]
    exact (I.mul J).congr fun z=>(point (H z)).symm
  · have Z := Real.continuous_sqrt.continuousAt.tendsto.comp D
    simpa only [Function.comp_def,η,Matrix.det_one,Real.sqrt_one] using Z

theorem rest_mass_original_state_vanishes_on_moving_far_sphere
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (k : RestPhysicalComponent) (n : ℝ→GraphUnitSphere) :
    Tendsto (fun r=>C.state τ k (restActualFarSpherePoint r (n r))) atTop (𝓝 0) := by
  let x := fun r=>restActualFarSpherePoint r (n r)
  have H : ∀ᶠ r in atTop,‖x r‖=r := (eventually_ge_atTop (0:ℝ)).mono
    (fun r hr=>rest_actual_farSpherePoint_norm r hr (n r))
  have T := (rest_actual_original_critical_read_on_any_moving_sphere L k x H).1.mul tendsto_inv_atTop_zero
  rw [mul_zero] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  change r*C.state τ k (x r)*r⁻¹=C.state τ k (x r)
  field_simp [hr.ne']

theorem rest_mass_same_original_f_moving_sphere_both_limits
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖→ restTimeWrittenSlice τ x∈V)
    (M : ℝ) (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 M))
    (n : ℝ→GraphUnitSphere) :
    let f := restMassSameWrittenF C τ
    let x := fun r=>restActualFarSpherePoint r (n r)
    Tendsto (fun r=>f (x r)) atTop (𝓝 1) ∧
      ∀ i : Ix3,Tendsto (fun r=>r^2*normCutSpatialPartial f (x r) i-2*M*(n r).val i)
        atTop (𝓝 0) := by
  let f := restMassSameWrittenF C τ
  let x := fun r=>restActualFarSpherePoint r (n r)
  have H : ∀ᶠ r in atTop,‖x r‖=r := (eventually_ge_atTop (0:ℝ)).mono
    (fun r hr=>rest_actual_farSpherePoint_norm r hr (n r))
  have Z := tendsto_nhds_unique (norm_actual_ADM_same_physical_sphere_mass_limit L tail) adm
  have b : L.coefficient (.inl (0,0))=2*M := by linarith only [Z]
  constructor
  · have v := (rest_mass_original_state_vanishes_on_moving_far_sphere L (.inl (0,0)) n).const_sub 1
    rw [sub_zero] at v
    exact v
  · intro i
    have T := ((rest_actual_original_critical_read_on_any_moving_sphere L (.inl (0,0)) x H).2 i).neg
    rw [neg_zero] at T
    apply T.congr'
    filter_upwards [H,eventually_gt_atTop S,eventually_gt_atTop (0:ℝ)] with r hR hS hr
    have xV : restTimeWrittenSlice τ (x r)∈V := tail _ (hR.symm ▸ hS)
    change -(r^2*graphDir (endUnitAxis i) (C.state τ (.inl (0,0))) (x r)+
      L.coefficient (.inl (0,0))*((x r) i/r))=_
    rw [(rest_mass_same_written_f_and_first_derivative C τ (x r) xV).2 i,b]
    have nr : (x r) i/r=(n r).val i := by
      change (r*(n r).val i)/r=_
      field_simp [hr.ne']
    rw [nr]
    ring

theorem rest_mass_same_original_gamma_moves_to_Euclidean
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (n : ℝ→GraphUnitSphere) (i j : Ix3) :
    Tendsto (fun r=>restMassSameWrittenGamma C τ (restActualFarSpherePoint r (n r)) i j)
      atTop (𝓝 ((1:Matrix Ix3 Ix3 ℝ) i j)) := by
  let x := fun r=>restActualFarSpherePoint r (n r)
  have a := rest_mass_original_state_vanishes_on_moving_far_sphere L (.inl (0,0)) n
  have u := rest_mass_original_state_vanishes_on_moving_far_sphere L (.inl (i.succ,j.succ)) n
  have p := rest_mass_original_state_vanishes_on_moving_far_sphere L (.inl (0,i.succ)) n
  have q := rest_mass_original_state_vanishes_on_moving_far_sphere L (.inl (0,j.succ)) n
  have E := ((a.const_sub 1).mul (u.add_const ((1:Matrix Ix3 Ix3 ℝ) i j))).add (p.mul q)
  simp only [sub_zero,zero_add,one_mul,zero_mul,add_zero] at E
  apply E.congr
  intro r
  have H : restMassSameWrittenGamma C τ (x r) i j-restActualOrbitDelta i j=
      (C.state τ (.inl (i.succ,j.succ)) (x r)-C.state τ (.inl (0,0)) (x r)*restActualOrbitDelta i j)-
      C.state τ (.inl (0,0)) (x r)*C.state τ (.inl (i.succ,j.succ)) (x r)+
      C.state τ (.inl (0,i.succ)) (x r)*C.state τ (.inl (0,j.succ)) (x r) :=
    rest_actual_same_orbitCut_exact_gamma_cancellation C τ (x r) i j
  change (1-C.state τ (.inl (0,0)) (x r))*(C.state τ (.inl (i.succ,j.succ)) (x r)+
      ((1:Matrix Ix3 Ix3 ℝ) i j))+C.state τ (.inl (0,i.succ)) (x r)*
      C.state τ (.inl (0,j.succ)) (x r)=restMassSameWrittenGamma C τ (x r) i j
  rw [Matrix.one_apply]
  unfold restActualOrbitDelta at H
  linear_combination -H

#print axioms rest_mass_native_matrix_ray_inverse_density
#print axioms rest_mass_same_original_f_moving_sphere_both_limits
#print axioms rest_mass_same_original_gamma_moves_to_Euclidean
end
end EMClassification.Tod3.RestHarmonic
