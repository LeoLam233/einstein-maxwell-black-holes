import TOD4_TOD5_GRAPH_ACTUAL_ORIGINAL_UNIT_MASS_PHASE_TRUE_PHYSICAL_PRESSURE_JETS_R4
import TOD4_GRAPH_ACTUAL_OUTER_ORIGINAL_HARMONIC_SHIFT_SAME_SLICE_R3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.Tod4
open EMClassification.Tod3.SwitchedFlux EMClassification.Tod3.RestHarmonic
open EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryRicci
noncomputable section

/-- The two actual C30R pressure formulae recover the metric
Killing norm and the physical sharp lapse ceiling on exactly the
same chart and potential. This spends no estimate. -/
theorem actualOuter_same_ernst_pressure_formulae_equal_metric_Killing_norm_and_lapse
    {V : Set SpaceTimeModel} (C : RestActualStationaryChart V)
    (ψ : SpaceTimeModel→ℝ) (τ : ℝ) (x : SpaceModel) :
    let z := restTimeWrittenSlice τ x
    let E := fun y=>C.ernst ψ (restTimeWrittenSlice τ y)
    let Φ := fun y=>C.complexPotential (restTimeWrittenSlice τ y)
    let U := actualWeakErnstU E x
    let D := Complex.normSq U
    let f := -C.metric z 0 0
    U≠0→actualOuterSamePhysicalLamSquare E Φ x=f/D ∧
      actualOuterSamePhysicalMassCeiling E Φ x=(1-f)/(2*D) := by
  intro z E Φ U D f U0
  let K := Φ x
  let p := U⁻¹-1
  let c := K/U
  have ord (w : ℂ) : w.re^2+w.im^2=Complex.normSq w := by
    rw [Complex.normSq_apply]
    ring
  have qc : Complex.normSq c=Complex.normSq K/D := by
    change Complex.normSq (K/U)=Complex.normSq K/Complex.normSq U
    rw [div_eq_mul_inv,map_mul,Complex.normSq_inv,←div_eq_mul_inv]
  have sq : Complex.normSq (1-U)=1-2*U.re+D := by
    unfold D
    rw [Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  have pq : Complex.normSq p=(1-2*U.re+D)/D := by
    have E : p=(1-U)/U := by unfold p;field_simp [U0]
    rw [E,div_eq_mul_inv,map_mul,Complex.normSq_inv,sq,←div_eq_mul_inv]
  have pr : p.re=U.re/D-1 := by
    unfold p D
    rw [Complex.sub_re,Complex.inv_re,Complex.one_re]
  have Uread : 2*U.re=1-f+Complex.normSq K := by
    have Eq : U=(1-E x)*(((2:ℝ)⁻¹:ℝ):ℂ) := by
      unfold U actualWeakErnstU
      rw [div_eq_mul_inv,Complex.ofReal_inv]
      norm_num
    rw [Eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.sub_re,Complex.one_re]
    have R : (E x).re=f-(C.electric z)^2-(C.magnetic z)^2 := by
      simp [E,z,f,RestActualStationaryChart.ernst,Complex.mul_re,pow_two]
    have F : Complex.normSq K=(C.electric z)^2+(C.magnetic z)^2 := by
      rw [←ord K]
      simp [K,Φ,z,RestActualStationaryChart.complexPotential,Complex.mul_re,Complex.mul_im]
    rw [R,F]
    ring
  have D0 : D≠0 := (Complex.normSq_pos.mpr U0).ne'
  have np : p.re^2+(-p.im)^2=Complex.normSq p := by rw [neg_sq]; exact ord p
  change (p.re^2+(-p.im)^2+c.re^2+c.im^2-1=f/D) ∧
    (p.re+1-(c.re^2+c.im^2)/2=(1-f)/(2*D))
  constructor
  · rw [show p.re^2+(-p.im)^2+c.re^2+c.im^2=(p.re^2+(-p.im)^2)+(c.re^2+c.im^2) by ring,
      np,ord,pq,qc]
    field_simp [D0]
    nlinarith only [Uread]
  · rw [ord,pr,qc]
    field_simp [D0]
    nlinarith only [Uread]

theorem actualOuter_harmonic_shift_written_time_slice_is_original_ernst_slice
    (t : ℝ) (x : SpaceModel) : actualGraphOuterTimeSlice t x=restTimeWrittenSlice t x := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · exact (rest_time_written_slice_reads t x (0:Ix3)).1.symm
  · exact (rest_time_written_slice_reads t x j).2.symm

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- On the same true mass-unit and duality-normalized physical
reception chart, the harmonic time cancellation uses exactly the
written stationary slice used for the normalized Ernst pair. -/
theorem actualOuter_original_unit_mass_phase_harmonic_shift_divergence_vanishes
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (B : RestActualOriginalPhysicalEndReceipt H τ)
    (pos : 0<B.sameADMMass) (q : ℂ) (q0 : Complex.normSq q=1) :
    let μ := B.sameADMMass
    let C := B.A.toPhysicalChart
    let F := (C.toActualMassUnits μ pos).toActualChargePhase q q0
    let Z := restTimeWrittenSlice (τ/μ)
    let γ := restActualPhysicalOrbitMetric F.metric ∘ Z
    let θ := restActualPhysicalOrbitShift F.metric ∘ Z
    ∀ x : SpaceModel,B.cutRadius<μ*‖x‖→
      actualHorizontalIntrinsicDivergence γ (actualGraphOuterRaisedShift γ θ) x=0 := by
  intro μ C F Z γ θ x X
  have hx : restActualMassCoordinateDilation μ (Z x)∈B.V := by
    rw [rest_mass_actual_dilation_of_real_slice μ τ pos.ne']
    apply B.cutDomain
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos]
    exact X
  have eq : actualGraphOuterTimeSlice (τ/μ)=Z :=
    funext (actualOuter_harmonic_shift_written_time_slice_is_original_ernst_slice (τ/μ))
  have hx' : restActualMassCoordinateDilation μ (actualGraphOuterTimeSlice (τ/μ) x)∈B.V := by
    rwa [eq]
  have J := actualGraph_original_harmonic_shift_divergence_zero_on_same_slice
    F (τ/μ) x hx'
  simpa only [eq] using J

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_ernst_pressure_formulae_equal_metric_Killing_norm_and_lapse
#print axioms EMClassification.Tod4.actualOuter_harmonic_shift_written_time_slice_is_original_ernst_slice
#print axioms EMClassification.Tod4.actualOuter_original_unit_mass_phase_harmonic_shift_divergence_vanishes

