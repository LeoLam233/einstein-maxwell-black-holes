import integration_tod3.PairedFluxActualOuterSameWeakScalarProduction
import integration_tod3.RestActualMassMovingMetric
import TOD4_GRAPH_ACTUAL_OUTER_NORMALIZED_SAME_LAPSE_R2

/-! On every genuinely moving Cartesian sphere the original
unit-mass chart supplies the same quotient γ and the two lapse
ratios. Neither takes a second asymptotic chart. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Metric Tod4 RestHarmonic RestNewton SwitchedFlux SpinClifford
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

theorem actual_outer_same_unit_mass_gamma_on_moving_sphere
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S) (mass : ℝ) (M₀ : 0<mass)
    (x : ℝ→SpaceModel) (rad : ∀ᶠ r in atTop,‖x r‖=r)
    (e : SpaceModel) (e₀ : ‖e‖=1) :
    let Cu := C.toActualMassUnits mass M₀
    Tendsto (fun r=>restMassSameWrittenGamma Cu (τ/mass) (x r)) atTop (𝓝 1) := by
  intro Cu
  let slope : ℝ→ℝ := fun r=>r/mass
  have up : Tendsto slope atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro y
    filter_upwards [eventually_ge_atTop (y*mass)] with r hr
    exact (le_div_iff₀ M₀).mpr hr
  let n : ℝ→GraphUnitSphere := fun r=>if h : ‖mass • x (r/mass)‖=r ∧ 0<r then
    ⟨r⁻¹ • mass • x (r/mass),by
      rw [mem_sphere,dist_zero_right]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.2),h.1,inv_mul_cancel₀ h.2.ne']⟩
    else ⟨e,by simpa only [mem_sphere,dist_zero_right] using e₀⟩
  have rad' : ∀ᶠ r in atTop,0<r ∧ ‖mass • x (r/mass)‖=r := by
    filter_upwards [up.eventually rad,eventually_gt_atTop (0:ℝ)] with r pr r₀
    have Pr : ‖x (r/mass)‖=r/mass := pr
    refine ⟨r₀,?_⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos M₀,Pr]
    field_simp [M₀.ne']
  have R : ∀ᶠ r in atTop,restActualFarSpherePoint r (n r)=mass • x (r/mass) := by
    filter_upwards [rad'] with r hr
    unfold n restActualFarSpherePoint
    rw [dite_eq_left ⟨hr.2,hr.1⟩]
    change r • (r⁻¹ • (mass • x (r/mass)))=_
    rw [smul_smul,mul_inv_cancel₀ hr.1.ne',one_smul]
  have up' : Tendsto (fun r : ℝ=>mass*r) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro y
    filter_upwards [eventually_ge_atTop (y/mass)] with r hr
    linarith only [(div_le_iff₀ M₀).mp hr]
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have O := (rest_mass_same_original_gamma_moves_to_Euclidean L n i j).congr'
    (R.mono fun r hr=>by rw [hr])
  apply (O.comp up').congr
  intro r
  change restMassSameWrittenGamma C τ (mass • x (mass*r/mass)) i j=
    restMassSameWrittenGamma Cu (τ/mass) (x r) i j
  rw [show mass*r/mass=r by field_simp [M₀.ne']]
  have D := rest_mass_actual_dilation_of_real_slice mass τ M₀.ne' (x r)
  unfold restMassSameWrittenGamma
  change -(C.metric (restTimeWrittenSlice τ (mass • x r)) 0 0)*
      C.metric (restTimeWrittenSlice τ (mass • x r)) i.succ j.succ+
      C.metric (restTimeWrittenSlice τ (mass • x r)) 0 i.succ*
      C.metric (restTimeWrittenSlice τ (mass • x r)) 0 j.succ=_
  change _= -(C.metric (restActualMassCoordinateDilation mass (restTimeWrittenSlice (τ/mass) (x r))) 0 0)*
      C.metric (restActualMassCoordinateDilation mass (restTimeWrittenSlice (τ/mass) (x r))) i.succ j.succ+
      C.metric (restActualMassCoordinateDilation mass (restTimeWrittenSlice (τ/mass) (x r))) 0 i.succ*
      C.metric (restActualMassCoordinateDilation mass (restTimeWrittenSlice (τ/mass) (x r))) 0 j.succ
  rw [D]

theorem actual_outer_lapse_ratios_from_same_real_scalar_rows
    (P b a j Λ m N : ℝ→ℝ) (A₁ J₁ : ℝ)
    (p : Tendsto (fun r=>P r/r) atTop (𝓝 1))
    (br : Tendsto (fun r=>b r/m r) atTop (𝓝 0))
    (mr : Tendsto (fun r=>m r/r) atTop (𝓝 1))
    (al : Tendsto a atTop (𝓝 A₁)) (jl : Tendsto j atTop (𝓝 J₁))
    (law : ∀ᶠ r in atTop,0<Λ r ∧ (Λ r)^2=(P r)^2+(b r)^2+(a r)^2+(j r)^2-1 ∧
      m r=P r+1-((a r)^2+(j r)^2)/2 ∧ Λ r≤N r ∧ N r≤m r) :
    Tendsto (fun r=>Λ r/r) atTop (𝓝 1) ∧ Tendsto (fun r=>N r/r) atTop (𝓝 1) := by
  let q := fun r=>Real.sqrt ((a r)^2+(j r)^2)
  have q2 (r : ℝ) : (q r)^2=(a r)^2+(j r)^2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have b' : Tendsto (fun r=>b r/r) atTop (𝓝 0) := by
    have B := br.mul mr
    simp only [zero_mul] at B
    apply B.congr'
    filter_upwards [mr.eventually_ne (one_ne_zero : (1:ℝ)≠0)] with r h
    have m₀ : m r≠0 := fun E=>h (by rw [E,zero_div])
    field_simp [m₀]
  have Q : Tendsto (fun r=>(q r)^2/r) atTop (𝓝 0) := by
    have C := ((al.pow 2).add (jl.pow 2)).mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
    simp only [mul_zero] at C
    exact C.congr (fun r=>by rw [q2,div_eq_mul_inv])
  have R := actualGraph_outer_normalized_same_lapse P b q Λ m N p b' Q (by
    filter_upwards [law] with r h
    rw [q2]
    exact ⟨h.1.le,by linarith only [h.2.1],h.2.2⟩)
  exact ⟨R.1,R.2.2⟩

#print axioms actual_outer_same_unit_mass_gamma_on_moving_sphere
#print axioms actual_outer_lapse_ratios_from_same_real_scalar_rows
end
end EMClassification.Tod3.SpinEnd