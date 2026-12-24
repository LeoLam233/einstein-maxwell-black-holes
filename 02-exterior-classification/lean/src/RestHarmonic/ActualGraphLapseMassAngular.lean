import integration_tod3.RestActualKomarSameADMClosedSphere
import integration_tod3.RestActualLapseMassEnergyPointwise
import TOD4_GRAPH_ACTUAL_MASS_NORMAL_FLUX_R3

/-! The mass boundary integrand is the density-weighted true
lapse current. All estimates are uniform over moving sphere
directions. Its limiting integral is 4π times the same ADM
mass, with no independent mass assigned to the lapse. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford ChartCovariance StationaryRicci Recovery RestNewton
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false

theorem rest_mass_native_bounded_times_zero
    (a b : ℝ→ℝ) (A : ℝ) (ab : ∀ᶠ r in atTop,|a r|≤A) (b0 : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun r=>a r*b r) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have B : Tendsto (fun r=>|b r|) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs,norm_zero] using b0.norm
  have V := B.const_mul A
  rw [mul_zero] at V
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ V
  filter_upwards [ab] with r h
  rw [sub_zero,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem rest_mass_native_lapse_direction_at_moving_sphere
    (N f q : SpaceModel→ℝ) (n : ℝ→GraphUnitSphere) (i : Ix3) (M : ℝ)
    (L : let x := fun r=>restActualFarSpherePoint r (n r)
      ∀ᶠ r in atTop,N (x r)*normCutSpatialPartial N (x r) i =
        (normCutSpatialPartial f (x r) i*(1-q (x r))+f (x r)*normCutSpatialPartial q (x r) i)/
          (2*(1-q (x r))^2))
    (Hf : Tendsto (fun r=>f (restActualFarSpherePoint r (n r))) atTop (𝓝 1))
    (Hq : Tendsto (fun r=>q (restActualFarSpherePoint r (n r))) atTop (𝓝 0))
    (Hdq : Tendsto (fun r=>r^2*normCutSpatialPartial q (restActualFarSpherePoint r (n r)) i) atTop (𝓝 0))
    (Hdf : Tendsto (fun r=>r^2*normCutSpatialPartial f (restActualFarSpherePoint r (n r)) i-
      2*M*(n r).val i) atTop (𝓝 0)) :
    Tendsto (fun r=>r^2*(N (restActualFarSpherePoint r (n r))*
      normCutSpatialPartial N (restActualFarSpherePoint r (n r)) i)-M*(n r).val i) atTop (𝓝 0) := by
  let x := fun r=>restActualFarSpherePoint r (n r)
  let A := fun r=>1-q (x r)
  let c := fun r=>(n r).val i
  let J := fun r=>r^2*normCutSpatialPartial f (x r) i-2*M*c r
  have A1 : Tendsto A atTop (𝓝 1) := by simpa only [sub_zero] using Hq.const_sub 1
  have P := ((Hdf.mul A1).add (Hf.mul Hdq)).div ((A1.pow 2).const_mul 2) (by norm_num)
  simp only [mul_zero,zero_add,one_pow,mul_one,zero_div] at P
  have nq : Tendsto (fun r=>c r*q (x r)) atTop (𝓝 0) :=
    rest_mass_native_bounded_times_zero c (fun r=>q (x r)) 1 (Eventually.of_forall (fun r=>by
      have ni : ‖(n r).val‖=1 := by simpa only [dist_zero_right] using mem_sphere.mp (n r).property
      exact (PiLp.norm_apply_le (n r).val i).trans_eq ni)) Hq
  have B := (nq.const_mul M).div A1 one_ne_zero
  simp only [mul_zero,zero_div] at B
  have U := P.add B
  rw [add_zero] at U
  apply U.congr'
  have evA : ∀ᶠ r in atTop,A r≠0 := A1.eventually
    (isClosed_singleton.isOpen_compl.mem_nhds (show (1:ℝ)∉({0}:Set ℝ) by norm_num))
  filter_upwards [L,evA] with r h ha
  have aa : A r≠0 := ha
  change (J r*A r+f (x r)*(r^2*normCutSpatialPartial q (x r) i))/(2*A r^2)+
    M*(c r*q (x r))/A r = r^2*(N (x r)*normCutSpatialPartial N (x r) i)-M*c r
  rw [h]
  change (J r*A r+f (x r)*(r^2*normCutSpatialPartial q (x r) i))/(2*A r^2)+
    M*(c r*q (x r))/A r =
    r^2*((normCutSpatialPartial f (x r) i*A r+f (x r)*normCutSpatialPartial q (x r) i)/(2*A r^2))-M*c r
  have qa : q (x r)=1-A r := by unfold A; ring
  rw [qa]
  unfold J
  field_simp [aa]
  ring

def restMassNativeLapseDensityCurrent (h : SpatialCov2) (N : SpaceModel→ℝ)
    (i : Ix3) (x : SpaceModel) : ℝ :=
  actualHorizontalChartDensity h x*restMassNativeLapseCurrent h N x i

theorem rest_mass_native_weighted_lapse_moving_angular_limit
    (h : SpatialCov2) (N : SpaceModel→ℝ) (n : ℝ→GraphUnitSphere) (M : ℝ)
    (Hρ : Tendsto (fun r=>actualHorizontalChartDensity h (restActualFarSpherePoint r (n r))) atTop (𝓝 1))
    (HQ : ∀ i j : Ix3,Tendsto (fun r=>(h (restActualFarSpherePoint r (n r)))⁻¹ i j)
       atTop (𝓝 ((1 : Matrix Ix3 Ix3 ℝ) i j)))
    (Hn : ∀ i : Ix3,Tendsto (fun r=>r^2*(N (restActualFarSpherePoint r (n r))*
       normCutSpatialPartial N (restActualFarSpherePoint r (n r)) i)-M*(n r).val i) atTop (𝓝 0)) :
    Tendsto (fun r=>actualMPNormalSphereRead (restMassNativeLapseDensityCurrent h N) 0 r (n r))
      atTop (𝓝 M) := by
  let x := fun r=>restActualFarSpherePoint r (n r)
  let c := fun (i : Ix3) r=>(n r).val i
  let Q := fun i j r=>(h (x r))⁻¹ i j
  let Q₀ := fun i j : Ix3=>(1:Matrix Ix3 Ix3 ℝ) i j
  let E := fun i r=>r^2*(N (x r)*normCutSpatialPartial N (x r) i)-M*c i r
  let V := fun i j r=>Q i j r*E j r+(Q i j r-Q₀ i j)*(M*c j r)
  have A (i : Ix3) : ∀ᶠ r in atTop,|c i r|≤1 := Eventually.of_forall fun r=>by
    have ni : ‖(n r).val‖=1 := by simpa only [dist_zero_right] using mem_sphere.mp (n r).property
    exact (PiLp.norm_apply_le (n r).val i).trans_eq ni
  have T (i j : Ix3) : Tendsto (fun r=>V i j r) atTop (𝓝 0) := by
    have G := (HQ i j).mul (Hn j)
    have D : Tendsto (fun r=>Q i j r-Q₀ i j) atTop (𝓝 0) := by
      have T₀ : Tendsto (Q i j) atTop (𝓝 (Q₀ i j)) := HQ i j
      simpa only [sub_self] using T₀.sub_const (Q₀ i j)
    have B := (rest_mass_native_bounded_times_zero (c j) _ 1 (A j) D).const_mul M
    simp only [mul_zero] at G B
    have Z := G.add B
    rw [add_zero] at Z
    apply Z.congr
    intro r
    change Q i j r*E j r+M*(c j r*(Q i j r-Q₀ i j))=V i j r
    unfold V
    ring
  have S (i : Ix3) : Tendsto (fun r=>∑ j : Ix3,V i j r) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _=>T i j)
  have H : Tendsto (fun r=>∑ i : Ix3,c i r*(∑ j : Ix3,V i j r)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun i _=>rest_mass_native_bounded_times_zero (c i) _ 1 (A i) (S i))
  have J := Hρ.mul (tendsto_const_nhds.add H : Tendsto
    (fun r=>M+(∑ i : Ix3,c i r*∑ j : Ix3,V i j r)) atTop (𝓝 (M+0)))
  rw [add_zero,one_mul] at J
  apply J.congr
  intro r
  have u := rest_actual_unit_direction_sumSquares (n r)
  rw [Fin.sum_univ_three] at u
  change (c 0 r)^2+(c 1 r)^2+(c 2 r)^2=1 at u
  have Qx : actualMPGreenSpherePoint 0 r (n r)=x r := by
    unfold x actualMPGreenSpherePoint restActualFarSpherePoint
    simp only [zero_add]
  unfold actualMPNormalSphereRead restMassNativeLapseDensityCurrent
  rw [Qx]
  unfold restMassNativeLapseCurrent restMassNativeGradient
  simp only [Fin.sum_univ_three]
  change actualHorizontalChartDensity h (x r)*(M+(c 0 r*(V 0 0 r+V 0 1 r+V 0 2 r)+
      c 1 r*(V 1 0 r+V 1 1 r+V 1 2 r)+c 2 r*(V 2 0 r+V 2 1 r+V 2 2 r)))=_
  unfold V Q₀ E
  norm_num [Matrix.one_apply,c]
  linear_combination -actualHorizontalChartDensity h (x r)*M*u

theorem rest_mass_native_angular_integral_is_fourPi_same_mass
    (h : SpatialCov2) (N : SpaceModel→ℝ) (M : ℝ)
    (L : ∀ n : ℝ→GraphUnitSphere,Tendsto (fun r=>actualMPNormalSphereRead
      (restMassNativeLapseDensityCurrent h N) 0 r (n r)) atTop (𝓝 M))
    (C : ∃ R : ℝ,∀ i,ContinuousOn (restMassNativeLapseDensityCurrent h N i) (restActualExteriorOpen R)) :
    Tendsto (fun r=>restActualExteriorAngularFlux (restMassNativeLapseDensityCurrent h N) r)
      atTop (𝓝 (4*Real.pi*M)) := by
  let _ : CompactSpace GraphUnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨R,H⟩ := C
  let J := restMassNativeLapseDensityCurrent h N
  have I : ∀ᶠ r : ℝ in atTop,Integrable (actualMPNormalSphereRead J 0 r) (volume : Measure SpaceModel).toSphere := by
    filter_upwards [eventually_gt_atTop R,eventually_gt_atTop (0:ℝ)] with r hr hp
    let f := fun n : GraphUnitSphere=>(r,n)
    have fC : Continuous f := continuous_const.prodMk continuous_id
    have fU : MapsTo f (univ : Set GraphUnitSphere) (Icc r r ×ˢ (univ : Set GraphUnitSphere)) :=
      fun _ _=>⟨⟨le_rfl,le_rfl⟩,mem_univ _⟩
    have U := (rest_actual_exterior_angular_density_continuous_annulus R r r hr hp J H).comp fC.continuousOn fU
    have W : Continuous (actualMPNormalSphereRead J 0 r) := continuousOn_univ.mp U
    exact W.integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have T := (rest_actual_sphere_average_limit_from_all_moving_directions _ M L I).const_mul (4*Real.pi)
  apply T.congr
  intro r
  unfold restActualSphereNormalizedAverage restActualExteriorAngularFlux
  field_simp [ne_of_gt Real.pi_pos]

#print axioms rest_mass_native_lapse_direction_at_moving_sphere
#print axioms rest_mass_native_weighted_lapse_moving_angular_limit
#print axioms rest_mass_native_angular_integral_is_fourPi_same_mass
end
end EMClassification.Tod3.RestHarmonic
