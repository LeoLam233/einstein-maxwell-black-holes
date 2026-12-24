import integration_tod3.RestActualSameGraphLapseOuterFlux
import integration_tod3.SpinActualSpatialVolumeAtlas

/-! Outgoing trace of the actual original maximal graph lapse.
The limiting value one is read from the same f and conormal as
the boundary flux; a second normalization of N is not supplied. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford Recovery
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem rest_mass_original_same_lapse_norm_at_every_moving_outer_ray
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖→ restTimeWrittenSlice τ x∈V)
    (M : ℝ) (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 M))
    (W : RestMassOriginalPhysicalGraphFar C τ)
    (N0 : ∀ x∈restActualExteriorOpen W.R,0≤W.N x)
    (n : ℝ→GraphUnitSphere) :
    Tendsto (fun r=>W.N (restActualFarSpherePoint r (n r))) atTop (𝓝 1) := by
  let f := restMassSameWrittenF C τ
  let γ := restMassSameWrittenGamma C τ
  let w := restMassSamePhysicalGraphShift C τ W.v
  let q := restMassConormalCorrection f γ w
  let x := fun r=>restActualFarSpherePoint r (n r)
  obtain ⟨R,B,WR,B0,E⟩ := rest_mass_one_true_graph_native_conormal_has_far_price L tail W
  have radii : ∀ᶠ r in atTop,‖x r‖=r := (eventually_ge_atTop (0:ℝ)).mono
    (fun r hr=>rest_actual_farSpherePoint_norm r hr (n r))
  have Lf := (rest_mass_same_original_f_moving_sphere_both_limits L tail M adm n).1
  have Q0 : Tendsto (fun r=>q (x r)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have U := (tendsto_inv_atTop_zero.pow 2).const_mul B
    rw [zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] at U
    refine squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ U
    filter_upwards [radii,eventually_gt_atTop R] with r hr hR
    rw [sub_zero,Real.norm_eq_abs,inv_pow,←div_eq_mul_inv]
    simpa only [hr] using (E (x r) (hr.symm ▸ hR)).2.1
  have Q1 : Tendsto (fun r=>1-q (x r)) atTop (𝓝 1) :=
    by simpa only [sub_zero] using Q0.const_sub 1
  have P := (Lf.div Q1 one_ne_zero).sqrt
  rw [div_one,Real.sqrt_one] at P
  apply P.congr'
  filter_upwards [radii,eventually_gt_atTop W.R] with r hr hW
  have xr : W.R<‖x r‖ := hr.symm ▸ hW
  change Real.sqrt (f (x r)/(1-q (x r)))=W.N (x r)
  rw [←W.sameLapse (x r) xr,Real.sqrt_sq (N0 _ xr)]

theorem rest_mass_lapse_atlas_has_true_outer_sequence_limit
    {Y : Type*} [TopologicalSpace Y] (A : ActualSpatialMetricAtlas Y) (N : Y→ℝ) (p : Y)
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖→ restTimeWrittenSlice τ x∈V)
    (M : ℝ) (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 M))
    (W : RestMassOriginalPhysicalGraphFar C τ)
    (N0 : ∀ x : Y,0<N x)
    (E : ∀ y∈restActualExteriorOpen W.R,N ((A.chart p).symm y)=W.N y)
    (n : GraphUnitSphere) :
    ∃ outer : ℕ→Y,Tendsto (fun k=>N (outer k)) atTop (𝓝 1) := by
  let r := fun k : ℕ=>W.R+1+(k:ℝ)
  let x := fun s=>restActualFarSpherePoint s n
  let outer := fun k=> (A.chart p).symm (x (r k))
  have rTop : Tendsto r atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop b] with k h
    change b≤W.R+1+(k:ℝ)
    linarith only [h,W.R1]
  have H (y : SpaceModel) (hy : y∈restActualExteriorOpen W.R) : 0≤W.N y :=
    E y hy ▸ (N0 ((A.chart p).symm y)).le
  have F := rest_mass_original_same_lapse_norm_at_every_moving_outer_ray L tail M adm W H (fun _=>n)
  refine ⟨outer,(F.comp rTop).congr (fun k=>?_ )⟩
  have pR : W.R<r k := by
    change W.R<W.R+1+(k:ℝ)
    linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have r0 : 0≤r k := (zero_le_one.trans W.R1).trans pR.le
  have xR : x (r k)∈restActualExteriorOpen W.R := by
    change W.R<‖x (r k)‖
    rw [show ‖x (r k)‖=r k from rest_actual_farSpherePoint_norm (r k) r0 n]
    exact pR
  exact (E _ xR).symm

#print axioms rest_mass_original_same_lapse_norm_at_every_moving_outer_ray
#print axioms rest_mass_lapse_atlas_has_true_outer_sequence_limit
end
end EMClassification.Tod3.RestHarmonic
