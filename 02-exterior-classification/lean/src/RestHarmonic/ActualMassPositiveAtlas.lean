import integration_tod3.RestActualAtlasLapseEnergy

/-! Positivity of the actual physical spatial volume and of a
true positive definite inverse metric. The lapse-energy zero test
therefore has pointwise, and not merely measure-theoretic, content
on the real original section. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford Matrix
open scoped Topology BigOperators ENNReal
noncomputable section
set_option autoImplicit false

theorem rest_mass_actual_atlas_volume_open_positive
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [Nonempty M] [SecondCountableTopology M] (A : ActualSpatialMetricAtlas M) :
    A.volume.IsOpenPosMeasure := by
  constructor
  intro U hU hne
  obtain ⟨x,hx⟩ := hne
  let e := A.chart x
  let z := e x
  let ρ := actualHorizontalChartDensity (A.metric x)
  let D := U∩e.source
  have xs := A.memSource x
  have zS := e.map_source xs
  have Dm : MeasurableSet D := (hU.inter e.open_source).measurableSet
  have Ds : D⊆e.source := inter_subset_right
  have E : A.volume D=A.chartVolume x D := by
    have P := congrArg (fun μ : Measure M=>μ D) (A.volume_read x)
    rwa [Measure.restrict_apply Dm,Measure.restrict_apply Dm,inter_eq_self_of_subset_left Ds] at P
  have H : A.chartVolume x D=(volume.withDensity (fun y : SpaceModel=>ENNReal.ofReal (ρ y))) (e '' D) := by
    unfold ActualSpatialMetricAtlas.chartVolume
    rw [nullAreaWrittenChartMeasure_apply e x (volume : Measure SpaceModel) ρ Dm,
      inter_eq_self_of_subset_left Ds]
  have pρ : 0<ρ z := Real.sqrt_pos.mpr (A.metricPositive x z zS)
  have Zρ : ContinuousAt ρ z := (A.chartDensity_continuousOn x).continuousAt (e.open_target.mem_nhds zS)
  have near : ∀ᶠ y in 𝓝 z,y∈e.target ∧ e.symm y∈U ∧ ρ z/2<ρ y := by
    have F : ContinuousAt e.symm z := e.symm.continuousOn.continuousAt (e.open_target.mem_nhds zS)
    have R : U∈𝓝 (e.symm z) := by rw [e.left_inv xs]; exact hU.mem_nhds hx
    filter_upwards [e.open_target.mem_nhds zS,F.eventually R,Zρ.eventually
      (Ioi_mem_nhds (show ρ z/2<ρ z by linarith))] with y yt yu yr
    exact ⟨yt,yu,yr⟩
  obtain ⟨r,r0,sub⟩ := Metric.mem_nhds_iff.mp near
  let B := Metric.ball z r
  have bI : B⊆e '' D := fun y hy=>by
    obtain ⟨t,u,_⟩ := sub hy
    exact ⟨e.symm y,⟨u,e.map_target t⟩,e.right_inv t⟩
  have bρ : ∀ᵐ y ∂(volume : Measure SpaceModel).restrict B,ENNReal.ofReal (ρ z/2)≤ENNReal.ofReal (ρ y) :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono (fun y hy=>ENNReal.ofReal_le_ofReal (sub hy).2.2.le)
  have b0 : 0<(volume : Measure SpaceModel) B :=
    Metric.isOpen_ball.measure_pos _ ⟨z,Metric.mem_ball_self r0⟩
  have P : 0<(volume.withDensity (fun y : SpaceModel=>ENNReal.ofReal (ρ y))) B := by
    rw [withDensity_apply _ Metric.isOpen_ball.measurableSet]
    have L := lintegral_mono_ae bρ
    rw [lintegral_const,Measure.restrict_apply_univ] at L
    exact (ENNReal.mul_pos (by positivity) b0.ne').trans_le L
  have U0 : 0<A.volume U := calc
    _ < (volume.withDensity (fun y : SpaceModel=>ENNReal.ofReal (ρ y))) B := P
    _ ≤ (volume.withDensity (fun y : SpaceModel=>ENNReal.ofReal (ρ y))) (e '' D) := measure_mono bI
    _ = A.volume D := H.symm.trans E.symm
    _ ≤ A.volume U := measure_mono inter_subset_left
  first | exact U0 | exact U0.ne'

theorem rest_mass_actual_inverse_positive_of_same_spatial_metric
    (h : Matrix Ix3 Ix3 ℝ) (D : IsUnit h.det)
    (H : ∀ v : Ix3→ℝ,v≠0→0<spinPhysicalQuadratic h v)
    (u : Ix3→ℝ) (u0 : u≠0) :
    0<spinPhysicalQuadratic h⁻¹ u := by
  let w := h⁻¹.mulVec u
  have hw : h.mulVec w=u := by
    unfold w
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ D,Matrix.one_mulVec]
  have w0 : w≠0 := by
    intro z
    apply u0
    rw [←hw,z,Matrix.mulVec_zero]
  have E : spinPhysicalQuadratic h⁻¹ u=spinPhysicalQuadratic h w := by
    calc
      _=∑ i : Ix3,u i*w i := by
        unfold spinPhysicalQuadratic w
        simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
      _=∑ i : Ix3,w i*(h.mulVec w) i := by rw [hw]; exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
      _=_ := by
        unfold spinPhysicalQuadratic
        simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
  rw [E]
  exact H _ w0

theorem rest_mass_actual_native_energy_zero_reads_exact_both_slots
    (h : SpatialCov2) (N Q : SpaceModel→ℝ) (x : SpaceModel)
    (hPos : ∀ u : Ix3→ℝ,u≠0→0<spinPhysicalQuadratic (h x)⁻¹ u)
    (N0 : 0<N x) (Q0 : 0≤Q x) (E : restMassNativeLapseEnergy h N Q x=0) :
    normCutSpatialPartial N x=0 ∧ Q x=0 := by
  have d0 : normCutSpatialPartial N x=0 := by
    by_contra no
    have P := rest_actual_original_lapse_energy_nonzero_from_true_gradient h N Q x hPos no Q0
    exact (lt_irrefl _ (E ▸ P))
  have J (i : Ix3) : normCutSpatialPartial N x i=0 := congrFun d0 i
  unfold restMassNativeLapseEnergy at E
  simp only [J,zero_mul,Finset.sum_const_zero,zero_add] at E
  exact ⟨d0,(mul_eq_zero.mp E).resolve_left (pow_ne_zero _ N0.ne')⟩

#print axioms rest_mass_actual_atlas_volume_open_positive
#print axioms rest_mass_actual_inverse_positive_of_same_spatial_metric
#print axioms rest_mass_actual_native_energy_zero_reads_exact_both_slots
end
end EMClassification.Tod3.RestHarmonic
