import integration_tod3.RestActualOriginalLapseOuterTrace
import integration_tod3.RestActualInnerGeometricBudget

/-! Original lapse traces are uniform on the same physical ends. Use the
all-moving-sphere theorem to choose a violating direction, rather than
postulating a uniform trace separately. The genuine compact end cores
then make every superlevel above one compact. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Metric MeasureTheory Tod4 SpinClifford Recovery
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem rest_mass_actual_uniform_far_value_from_all_moving_rays
    (u : SpaceModel→ℝ) (v : ℝ) (n₀ : GraphUnitSphere)
    (read : ∀ n : ℝ→GraphUnitSphere,Tendsto (fun r=>u (restActualFarSpherePoint r (n r))) atTop (𝓝 v)) :
    ∀ ε>0,∃ r>0,∀ x : SpaceModel,r≤‖x‖→ |u x-v|≤ε := by
  classical
  intro ε ε0
  let bad := fun r : ℝ=>∃ n : GraphUnitSphere,ε< |u (restActualFarSpherePoint r n)-v|
  let pick := fun r : ℝ=>if h : bad r then Classical.choose h else n₀
  have read' := (read pick).eventually (Metric.ball_mem_nhds v ε0)
  obtain ⟨r,hr⟩ := eventually_atTop.1 read'
  let R := max r 1
  have R0 : 0<R := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨R,R0,fun x hx=>?_⟩
  let ρ := ‖x‖
  have hρ : 0<ρ := R0.trans_le hx
  let n : GraphUnitSphere := ⟨ρ⁻¹ • x,by
    apply Metric.mem_sphere.mpr
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hρ.le),
      show ‖x‖=ρ from rfl,inv_mul_cancel₀ hρ.ne']⟩
  have p : restActualFarSpherePoint ρ n=x := by
    change ρ • (ρ⁻¹ • x)=x
    rw [smul_smul,mul_inv_cancel₀ hρ.ne',one_smul]
  by_contra! E
  have V : bad ρ := ⟨n,by rw [p]; exact E⟩
  have B : ε< |u (restActualFarSpherePoint ρ (pick ρ))-v| := by
    rw [show pick ρ=Classical.choose V from dite_eq_left V]
    exact Classical.choose_spec V
  have J := hr ρ ((le_max_left r 1).trans hx)
  rw [Real.dist_eq] at J
  exact not_lt_of_ge J.le B

theorem rest_mass_actual_original_lapse_uniform_on_same_harmonic_cut
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖→ restTimeWrittenSlice τ x∈V)
    (M : ℝ) (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 M))
    (W : RestMassOriginalPhysicalGraphFar C τ)
    (N0 : ∀ x∈restActualExteriorOpen W.R,0≤W.N x) (n₀ : GraphUnitSphere) :
    ∀ ε>0,∃ r>W.R,∀ x : SpaceModel,r≤‖x‖→ |W.N x-1|≤ε := by
  intro ε ε0
  obtain ⟨r,_,hr⟩ := rest_mass_actual_uniform_far_value_from_all_moving_rays W.N 1 n₀
    (rest_mass_original_same_lapse_norm_at_every_moving_outer_ray L tail M adm W N0) ε ε0
  refine ⟨max r (W.R+1),(lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right _ _),?_⟩
  exact fun x hx=>hr x ((le_max_left _ _).trans hx)

variable {Y : Type*} [TopologicalSpace Y] {A : ActualSpatialMetricAtlas Y}

def RestMassActualEscapingCollar.UniformZeroLapse (P : RestMassActualEscapingCollar A) (N : Y→ℝ) : Prop :=
  ∀ ε>0,∃ b : ℝ,∀ y∈P.U,b≤P.σ y→ |N y|≤ε

theorem RestMassActualEscapingCollar.actual_face_linear_lapse_has_uniform_zero_trace
    (P : RestMassActualEscapingCollar A) (N ρ : Y→ℝ) (K : ℝ)
    (read : ∀ x∈P.U,ρ x=Real.exp (-P.σ x))
    (vanish : ∀ x∈P.U,|N x|≤K*ρ x) : P.UniformZeroLapse N := by
  intro ε ε0
  have L : Tendsto (fun s : ℝ=>K*Real.exp (-s)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K
  obtain ⟨b,hb⟩ := eventually_atTop.1 (L.eventually (Iio_mem_nhds ε0))
  refine ⟨b,fun x hx h=>?_⟩
  exact (vanish x hx).trans (show K*ρ x≤ε by rw [read x hx]; exact (hb _ h).le)

theorem RestMassActualEscapingCollar.actual_inner_trace_has_genuine_sequence
    (P : RestMassActualEscapingCollar A) (N : Y→ℝ) (zero : P.UniformZeroLapse N)
    (deep : ∀ a : ℝ,∃ y∈P.U,a≤P.σ y) :
    ∃ y : ℕ→Y,Tendsto (fun n=>N (y n)) atTop (𝓝 0) := by
  choose y yU yσ using fun n : ℕ=>deep (P.base+(n:ℝ))
  refine ⟨y,?_⟩
  apply Metric.tendsto_nhds.2
  intro ε ε0
  obtain ⟨b,hb⟩ := zero (ε/2) (half_pos ε0)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (b-P.base)]
    with n hn
  have R : b≤P.σ (y n) := by linarith only [yσ n,hn]
  rw [Real.dist_eq,sub_zero]
  exact (hb _ (yU n) R).trans_lt (half_lt_self ε0)

theorem RestMassActualEscapingCollar.actual_zero_lapse_has_uniform_wide_band_sequence
    (P : RestMassActualEscapingCollar A) (N : Y→ℝ) (Nc : Continuous N) (zero : P.UniformZeroLapse N) :
    ∃ δ : ℕ→ℝ,Tendsto δ atTop (𝓝 0) ∧
      ∀ n,0≤δ n ∧ ∀ x∈P.nativeWideBand n,|N x|≤δ n := by
  have B (n : ℕ) : ∃ d : ℝ,0≤d ∧
      (∀ x∈P.nativeWideBand n,|N x|≤d) ∧
      ∀ C≥0,(∀ x∈P.nativeWideBand n,|N x|≤C)→d≤C := by
    by_cases H : (P.nativeWideBand n).Nonempty
    · obtain ⟨x,hx,cap⟩ := (P.nativeWideBand_compact n).exists_isMaxOn H Nc.abs.continuousOn
      exact ⟨|N x|,abs_nonneg _,fun y hy=>cap hy,fun _ _ h=>h x hx⟩
    · exact ⟨0,le_rfl,fun x hx=>False.elim (H ⟨x,hx⟩),fun _ h _=>h⟩
  choose δ d0 hδ least using B
  refine ⟨δ,?_,fun n=>⟨d0 n,hδ n⟩⟩
  apply Metric.tendsto_nhds.2
  intro ε ε0
  obtain ⟨b,hb⟩ := zero (ε/2) (half_pos ε0)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (b-P.base+1)]
    with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (d0 n)]
  refine (least n (ε/2) (half_pos ε0).le (fun x hx=>hb x hx.1 ?_)).trans_lt (half_lt_self ε0)
  have J := hx.2.1
  change P.base+(n:ℝ)-1≤P.σ x at J
  linarith only [hn,J]

theorem rest_mass_actual_lapse_superlevels_from_same_finite_end_cores
    {I : Type*} (A : ActualSpatialMetricAtlas Y) (p : Y) (R : ℝ)
    (P : I→RestMassActualEscapingCollar A) (N : Y→ℝ) (Nc : Continuous N)
    (out : ∀ ε>0,∃ r>R,∀ x∈(A.chart p).source,r≤‖A.chart p x‖→ |N x-1|≤ε)
    (inside : ∀ i,(P i).UniformZeroLapse N)
    (core : ∀ r>R,∀ b : I→ℝ,(∀ i,(P i).base≤b i)→
      IsCompact {x : Y | ¬(x∈(A.chart p).source ∧ r≤‖A.chart p x‖) ∧
        ∀ i,¬ (x∈(P i).U ∧ b i≤(P i).σ x)}) :
    ∀ q,1<q→IsCompact {x : Y | q≤N x} := by
  intro q hq
  let ε := (q-1)/2
  have ε0 : 0<ε := half_pos (sub_pos.mpr hq)
  obtain ⟨r,rR,outR⟩ := out ε ε0
  choose c cN using fun i=>inside i ε ε0
  let b := fun i=>max ((P i).base) (c i)
  have K := core r rR b (fun i=>le_max_left _ _)
  apply K.of_isClosed_subset (isClosed_le continuous_const Nc)
  intro x hx
  refine ⟨?_,fun i hi=>?_⟩
  · rintro ⟨xs,xr⟩
    have E := le_abs_self (N x-1)
    have C := outR x xs xr
    change q≤N x at hx
    dsimp [ε] at C
    linarith only [E,C,hq,hx]
  · have E := le_abs_self (N x)
    have C := cN i x hi.1 ((le_max_right _ _).trans hi.2)
    change q≤N x at hx
    dsimp [ε] at C
    linarith only [E,C,hq,hx]

#print axioms rest_mass_actual_uniform_far_value_from_all_moving_rays
#print axioms rest_mass_actual_original_lapse_uniform_on_same_harmonic_cut
#print axioms RestMassActualEscapingCollar.actual_face_linear_lapse_has_uniform_zero_trace
#print axioms RestMassActualEscapingCollar.actual_inner_trace_has_genuine_sequence
#print axioms RestMassActualEscapingCollar.actual_zero_lapse_has_uniform_wide_band_sequence
#print axioms rest_mass_actual_lapse_superlevels_from_same_finite_end_cores
end
end EMClassification.Tod3.RestHarmonic
