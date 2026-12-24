import integration_tod3.RestActualInnerPhysicalCollarVolumePrice
import integration_tod3.RestActualInnerProfileFamily

/-! A finite angular chart cover pays the measure price in the same original
graph volume. In particular the compact-face logarithmic bands have volumes
tending to zero; cylindrical translates cost a single fixed volume bound. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function MeasureTheory Tod4 SpinClifford Recovery
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [Nonempty Y] [SecondCountableTopology Y]
  {A : ActualSpatialMetricAtlas Y}

structure RestMassActualPhysicalVolumeSlab
    (A : ActualSpatialMetricAtlas Y) (S : Set Y) (l r : ℝ) where
  p : Y
  angular : Set (ℝ×ℝ)
  compactAngles : IsCompact angular
  measurableAngles : MeasurableSet angular
  Smeas : MeasurableSet S
  source : S⊆(A.chart p).source
  writtenMeas : MeasurableSet ((A.chart p) '' S)
  location : (A.chart p) '' S⊆restMassInnerAxialProductEquiv ⁻¹' (Icc l r×ˢangular)
  densityBound : ℝ
  nonneg : 0≤densityBound
  density : ∀ z∈((A.chart p) '' S),actualHorizontalChartDensity (A.metric p) z≤densityBound

def RestMassActualPhysicalVolumeSlab.angularPrice
    {S : Set Y} {l r : ℝ} (C : RestMassActualPhysicalVolumeSlab A S l r) : ℝ :=
  C.densityBound*((volume : Measure ℝ).prod (volume : Measure ℝ) C.angular).toReal

theorem RestMassActualPhysicalVolumeSlab.real_volume_bound
    {S : Set Y} {l r : ℝ} (C : RestMassActualPhysicalVolumeSlab A S l r) (lr : l≤r) :
    A.volume S≠⊤ ∧ (A.volume S).toReal≤C.angularPrice*(r-l) := by
  let μ : Measure (ℝ×ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have M : μ C.angular≠⊤ := C.compactAngles.measure_lt_top.ne
  have L := rest_mass_actual_inner_collar_volume_le_slabs A C.p S C.Smeas C.source C.writtenMeas
    l r C.angular C.measurableAngles C.location C.densityBound C.density
  change A.volume S≤ENNReal.ofReal C.densityBound*ENNReal.ofReal (r-l)*μ C.angular at L
  have F : ENNReal.ofReal C.densityBound*ENNReal.ofReal (r-l)*μ C.angular≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) M
  refine ⟨(lt_of_le_of_lt L (lt_top_iff_ne_top.mpr F)).ne,?_⟩
  have R := ENNReal.toReal_mono F L
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal C.nonneg,
    ENNReal.toReal_ofReal (sub_nonneg.mpr lr)] at R
  unfold angularPrice
  change (A.volume S).toReal≤(C.densityBound*(μ C.angular).toReal)*(r-l)
  exact R.trans_eq (by ring)

theorem rest_mass_actual_finite_angular_cover_volume_uniform
    {I : Type*} [Fintype I] (B : Set Y) (S : I→Set Y) (r l : ℝ) (lr : l≤r)
    (cover : B⊆⋃ i,S i)
    (C : ∀ i,RestMassActualPhysicalVolumeSlab A (S i) l r)
    (D : I→ℝ) (price : ∀ i,(C i).angularPrice≤D i) :
    (A.volume B).toReal≤(∑ i,D i)*(r-l) := by
  have U : A.volume (⋃ i,S i)≠⊤ := by
    have K := measure_iUnion_le (μ:=A.volume) S
    rw [tsum_fintype] at K
    have L : (∑ i,A.volume (S i))≠⊤ := ENNReal.sum_ne_top.mpr
      (fun i _=>(C i).real_volume_bound lr |>.1)
    exact (lt_of_le_of_lt K (lt_top_iff_ne_top.mpr L)).ne
  have J : (A.volume B).toReal≤(A.volume (⋃ i,S i)).toReal :=
    ENNReal.toReal_mono U (measure_mono cover)
  have K : (A.volume (⋃ i,S i)).toReal≤∑ i,(A.volume (S i)).toReal :=
    measureReal_iUnion_fintype_le S
  refine J.trans (K.trans ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _=>((C i).real_volume_bound lr).2.trans
    (mul_le_mul_of_nonneg_right (price i) (sub_nonneg.mpr lr)))

omit [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y] [SecondCountableTopology Y] in
theorem RestMassActualEscapingCollar.actual_compact_face_log_band_reads_thin_slab
    (P : RestMassActualEscapingCollar A) (ρ : Y→ℝ)
    (read : ∀ x∈P.U,ρ x=Real.exp (-P.σ x)) (n : ℕ) :
    ∀ x∈P.nativeWideBand n,ρ x∈Icc (0:ℝ) (Real.exp (-(P.base+(n:ℝ)-1))) := by
  intro x hx
  rcases hx with ⟨xU,h⟩
  rw [read x xU]
  exact ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr (neg_le_neg h.1)⟩

theorem RestMassActualEscapingCollar.actual_face_wide_volume_goes_to_zero
    {I : Type*} [Fintype I] (P : RestMassActualEscapingCollar A)
    (S : ℕ→I→Set Y)
    (cover : ∀ n,P.nativeWideBand n⊆⋃ i,S n i)
    (C : ∀ n i,RestMassActualPhysicalVolumeSlab A (S n i) 0 (Real.exp (-(P.base+(n:ℝ)-1))))
    (D : I→ℝ) (price : ∀ n i,(C n i).angularPrice≤D i) :
    Tendsto (fun n=>(A.volume (P.nativeWideBand n)).toReal) atTop (𝓝 0) := by
  have rise : Tendsto (fun n : ℕ=>P.base+(n:ℝ)-1) atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (r-P.base+1)]
      with n hn
    linarith only [hn]
  have T : Tendsto (fun n : ℕ=>(∑ i,D i)*Real.exp (-(P.base+(n:ℝ)-1))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp rise).const_mul (∑ i,D i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds T
    (fun _=>ENNReal.toReal_nonneg) (fun n=>?_ )
  simpa only [sub_zero] using
    rest_mass_actual_finite_angular_cover_volume_uniform (P.nativeWideBand n) (S n)
      _ 0 (Real.exp_pos _).le (cover n) (C n) D (price n)

theorem RestMassActualEscapingCollar.actual_cylinder_wide_volume_stays_bounded
    {I : Type*} [Fintype I] (P : RestMassActualEscapingCollar A)
    (S : ℕ→I→Set Y)
    (cover : ∀ n,P.nativeWideBand n⊆⋃ i,S n i)
    (C : ∀ n i,RestMassActualPhysicalVolumeSlab A (S n i)
      (P.base+(n:ℝ)-1) (P.base+(n:ℝ)+2))
    (D : I→ℝ) (price : ∀ n i,(C n i).angularPrice≤D i) :
    ∀ n,(A.volume (P.nativeWideBand n)).toReal≤3*(∑ i,D i) := by
  intro n
  have J := rest_mass_actual_finite_angular_cover_volume_uniform (P.nativeWideBand n) (S n)
    (P.base+(n:ℝ)+2) (P.base+(n:ℝ)-1) (by linarith) (cover n) (C n) D (price n)
  exact J.trans_eq (by ring)

#print axioms RestMassActualPhysicalVolumeSlab.real_volume_bound
#print axioms rest_mass_actual_finite_angular_cover_volume_uniform
#print axioms RestMassActualEscapingCollar.actual_compact_face_log_band_reads_thin_slab
#print axioms RestMassActualEscapingCollar.actual_face_wide_volume_goes_to_zero
#print axioms RestMassActualEscapingCollar.actual_cylinder_wide_volume_stays_bounded
end
end EMClassification.Tod3.RestHarmonic
