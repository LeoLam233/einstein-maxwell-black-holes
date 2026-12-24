import integration_tod3.SpinActualMarkedCompactAmplitudeData
import integration_tod3.RestActualMassPositiveAtlas
import integration_tod3.SpinActualMarkedNormalizedSpinor

/-! The compact annulus estimate for the genuine χ_T²ξ sequence
provides an actual zero of the original smooth annihilator.
This uses the original physical measure and a uniform germ of
χ_T=1 near an actual point, not a compactness subsequence. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic SpinRegularization
open scoped Topology ContDiff BigOperators NNReal Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_compact_annulus_mass_zero_gives_same_spinor_zero
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (ξ : ∀ x,F.PhysicalFiber x) (ξs : F.SmoothSection ξ)
    (U : Set M) (Uo : IsOpen U) (Une : U.Nonempty) (Ufin : A.volume U≠⊤) :
    let ψ := fun n=>F.actualSquaredCutoffTest (D.markedCutoff n) ξ
    let v := fun n=>F.markedPhysicalSpinRegularizer (D.markedRegularizer n) (ψ n)
    (∀ n,IntegrableOn (fun x=>(v n x)^2) U A.volume) →
    Tendsto (fun n=>∫ x in U,(v n x)^2 ∂A.volume) atTop (𝓝 0) →
    ∃ x∈U,F.squaredNorm (ξ x)=0 := by
  intro ψ v vI vL
  let _ : A.volume.IsOpenPosMeasure := rest_mass_actual_atlas_volume_open_positive A
  let U₀ := fun x=>F.squaredNorm (ξ x)
  have Uc : Continuous U₀ := F.physical_squaredNorm_continuous_from_native_tests ξ
    (fun p a=>(ξs p a).continuousOn)
  by_contra! all
  obtain ⟨x,hx⟩ := Une
  have up : 0<U₀ x := lt_of_le_of_ne (F.actual_marked_squaredNorm_nonnegative (ξ x)) (Ne.symm (all x hx))
  let a := U₀ x/2
  let H := D.height x+1
  let W := U∩U₀ ⁻¹' Ioi a∩D.height ⁻¹' Iio H
  have Wo : IsOpen W := (Uo.inter (isOpen_Ioi.preimage Uc)).inter
    (isOpen_Iio.preimage D.height_smooth.continuous)
  have Wx : x∈W := by
    refine ⟨⟨hx,?_⟩,?_⟩
    · change U₀ x/2<U₀ x
      linarith only [up]
    · change D.height x<D.height x+1
      linarith
  have WU : W⊆U := fun _ h=>h.1.1
  have Wp : 0<A.volume W := Wo.measure_pos _ ⟨x,Wx⟩
  have Wt : A.volume W≠⊤ := ne_of_lt ((measure_mono WU).trans_lt (lt_top_iff_ne_top.mpr Ufin))
  let ν := A.volume.restrict W
  let _ : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr Wt⟩
  have a0 : 0<a := by unfold a; linarith only [up]
  have Va : 0<Real.sqrt a*A.volume.real W := by
    exact mul_pos (Real.sqrt_pos.2 a0) (ENNReal.toReal_pos Wp.ne' Wt)
  have cost : ∀ᶠ n in atTop,Real.sqrt a*A.volume.real W≤∫ z in U,(v n z)^2 ∂A.volume := by
    filter_upwards [actual_c30r_spin_cutoffScale_escapes.eventually_ge_atTop H] with n hn
    have T0 : 0<actualC30RSpinCutoffScale n := by unfold actualC30RSpinCutoffScale; positivity
    have lower (z : M) (hz : z∈W) : Real.sqrt a≤(v n z)^2 := by
      have ht : D.height z≤actualC30RSpinCutoffScale n := hz.2.le.trans hn
      have c : D.markedCutoff n z=1 :=
        (actual_spin_smooth_tail_cutoff_reads _ _ T0).2.2.1 ht
      unfold v ActualC30RMarkedSpinLift.markedPhysicalSpinRegularizer
      rw [source_f_square]
      change Real.sqrt a≤Real.sqrt (F.squaredNorm (ψ n z)+(D.markedRegularizer n z)^2)
      unfold ψ
      rw [F.actual_squaredCutoffTest_fibre_norm,c,one_pow,one_mul]
      exact Real.sqrt_le_sqrt (hz.1.2.le.trans (le_add_of_nonneg_right (sq_nonneg _)))
    have Li : Integrable (fun z=>(v n z)^2) ν := (vI n).mono_set WU
    have oL := integral_mono_ae (integrable_const (Real.sqrt a)) Li
      ((ae_restrict_mem (μ:=A.volume) Wo.measurableSet).mono lower)
    have cL : (∫ _ : M,Real.sqrt a ∂ν)=Real.sqrt a*A.volume.real W := by
      rw [integral_const,smul_eq_mul,mul_comm]
      unfold Measure.real ν
      rw [Measure.restrict_apply_univ]
    rw [cL] at oL
    exact oL.trans (setIntegral_mono_set (vI n)
      (ae_of_all (A.volume.restrict U) (fun z=>sq_nonneg (v n z)))
      (ae_of_all A.volume (fun _ hz=>WU hz)))
  have B := ge_of_tendsto vL cost
  exact Va.not_ge B

#print axioms ActualSpinEndHeightCover.actual_compact_annulus_mass_zero_gives_same_spinor_zero
end
end EMClassification.Tod3.SpinEnd