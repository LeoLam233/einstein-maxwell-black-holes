import integration_tod3.SpinActualMarkedHilbertWriteMeasurable
import integration_tod3.SpinActualWrittenVolumeTransfer
import integration_tod3.SpinActualNativeCubeL2Transport
import integration_tod3.SpinActualWeightedDiracDuality

/-! A global physical L²(ω μ) spinor has ordinary local L²
components in any genuine chart. The two lower bounds are
obtained on one sufficiently small ball; there is no uniform
positive lower bound on the decaying global weight. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinWeak
open scoped Topology ContDiff BigOperators Matrix NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000

theorem actual_spin_component_squares_le_normSquare (z : Spin) (a : Fin 2) :
    ((z a).re)^2≤sqSpin z ∧ ((z a).im)^2≤sqSpin z := by
  fin_cases a
  · change ((z 0).re)^2≤sqSpin z ∧ ((z 0).im)^2≤sqSpin z
    constructor <;> unfold sqSpin hRe <;>
      nlinarith [sq_nonneg (z 0).re,sq_nonneg (z 0).im,sq_nonneg (z 1).re,sq_nonneg (z 1).im]
  · change ((z 1).re)^2≤sqSpin z ∧ ((z 1).im)^2≤sqSpin z
    constructor <;> unfold sqSpin hRe <;>
      nlinarith [sq_nonneg (z 0).re,sq_nonneg (z 0).im,sq_nonneg (z 1).re,sq_nonneg (z 1).im]

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [Nonempty M] {A : ActualSpatialMetricAtlas M}

namespace ActualSpinBorelPartition

theorem actual_writeHilbert_native_ordinaryLocalL2
    (B : ActualSpinBorelPartition A) (F : ActualC30RMarkedSpinLift A)
    (v : M→ActualSpinHilbert) (vm : Measurable v) (weight : M→ℝ≥0) (wm : Measurable weight)
    (vL : MemLp v 2 (SpinWeightedMeasure A.volume weight))
    (p : M) {U : Set SpaceModel} (m : MeasurableSet U) (sub : U⊆(A.chart p).target)
    (a b : ℝ) (a0 : 0<a) (b0 : 0<b)
    (ρlow : ∀ y∈U,a≤actualHorizontalChartDensity (A.metric p) y)
    (wlow : ∀ y∈U,b≤(weight ((A.chart p).symm y):ℝ)) :
    ActualNativeSpinLocalL2 U (F.writtenSection (B.writeHilbert F v) p) := by
  let e := A.chart p
  let f := nullAreaChartExtension e p
  let D := A.physicalImage p U
  let ρ := actualHorizontalChartDensity (A.metric p)
  let μ := (MeasureTheory.volume : Measure SpaceModel).restrict U
  let W := B.writeHilbert F v
  let u := F.writtenSection W p
  let N := fun x=>‖v x‖^2
  let P := fun x=>(weight x:ℝ)*N x
  have I : Integrable N (SpinWeightedMeasure A.volume weight) :=
    (memLp_two_iff_integrable_sq_norm vm.stronglyMeasurable.aestronglyMeasurable).mp vL
  have IP : Integrable P A.volume := by
    have E := (integrable_withDensity_iff_integrable_coe_smul wm).mp I
    exact E
  have mp := A.writtenWindow_measurePreserving p m sub
  have J : Integrable P (A.volume.restrict D) := IP.integrableOn
  have Iw : Integrable (P ∘ f) ((A.writtenVolume p).restrict U) := by
    have E : Integrable P (Measure.map f ((A.writtenVolume p).restrict U)) := by
      rw [mp.map_eq]
      exact J
    exact E.comp_measurable mp.measurable
  have rm : AEMeasurable (fun y=>ENNReal.ofReal (ρ y)) μ :=
    ((((A.chartDensity_continuousOn p).mono sub).aemeasurable m)).ennreal_ofReal
  change Integrable (P ∘ f) (((MeasureTheory.volume : Measure SpaceModel).withDensity
    (fun y=>ENNReal.ofReal (ρ y))).restrict U) at Iw
  rw [restrict_withDensity m] at Iw
  have Ik := (integrable_withDensity_iff_integrable_smul₀' rm
    (ae_of_all μ (fun y=>ENNReal.ofReal_lt_top))).mp Iw
  have eρ (y : SpaceModel) : 0≤ρ y := Real.sqrt_nonneg _
  have IV : Integrable (fun y=>ρ y*((weight (f y):ℝ)*‖v (f y)‖^2)) μ := by
    simpa only [ENNReal.toReal_ofReal (eρ _),Function.comp_apply,P,N,smul_eq_mul] using Ik
  have nv : Measurable (fun y=>‖v (f y)‖^2) :=
    ((vm.comp (nullAreaChartExtension_measurable e p)).norm).pow_const 2
  have fe (y : SpaceModel) (hy : y∈U) : f y=e.symm y := by
    classical
    have ht : y∈e.target := sub hy
    change (if y∈e.target then e.symm y else p)=e.symm y
    rw [ite_eq_left ht]
  have bound : Integrable (fun y=>‖v (f y)‖^2) μ := by
    apply ((IV.const_mul ((a*b)⁻¹))).mono' nv.stronglyMeasurable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem m] with y hy
    have H₁ := mul_le_mul (ρlow y hy) (wlow y hy) b0.le (eρ y)
    have H₂ := mul_le_mul_of_nonneg_right H₁ (sq_nonneg ‖v (f y)‖)
    rw [←fe y hy] at H₂
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖v (f y)‖)]
    apply (le_inv_mul_iff₀ (mul_pos a0 b0)).mpr
    simpa only [mul_assoc] using H₂
  have same (y : SpaceModel) (hy : y∈U) : sqSpin (u y)=‖v (f y)‖^2 := by
    have E := (F.squaredNorm_writtenSection W p y (sub hy)).symm.trans
      (B.readHilbert_norm_sq_same_fibre F W (e.symm y)).symm
    rw [B.chosen_read_write_inverse F v,←fe y hy] at E
    exact E
  have Uread : Measurable (fun y : U=>u y.val) := by
    let i : U→e.target := fun y=>⟨y.val,sub y.property⟩
    have im : Measurable i := measurable_subtype_coe.subtype_mk
    exact (B.writeHilbert_writtenSection_measurable_on_actual_target F v vm p).comp im
  obtain ⟨u₀,u₀m,eq⟩ := (MeasurableEmbedding.subtype_coe m).exists_measurable_extend Uread
    (fun _=>⟨0⟩)
  have uAE : u=ᵐ[μ]u₀ := by
    filter_upwards [ae_restrict_mem m] with y hy
    exact (congrFun eq (⟨y,hy⟩ : U)).symm
  have comp (g : ℂ→ℝ) (gm : Measurable g) (j : Fin 2) :
      AEStronglyMeasurable (fun y=>g (u y j)) μ := by
    have C : AEStronglyMeasurable (fun y=>g (u₀ y j)) μ :=
      (gm.comp ((measurable_pi_apply j).comp u₀m)).stronglyMeasurable.aestronglyMeasurable
    exact C.congr (uAE.mono (fun y hy=>congrArg (fun s : Spin=>g (s j)) hy.symm))
  constructor
  · intro j
    have M := comp Complex.re Complex.continuous_re.measurable j
    apply (memLp_two_iff_integrable_sq_norm M).mpr
    apply bound.mono' (M.norm.pow 2)
    filter_upwards [ae_restrict_mem m] with y hy
    change ‖‖(u y j).re‖^2‖≤‖v (f y)‖^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,sq_abs,←same y hy]
    exact (actual_spin_component_squares_le_normSquare (u y) j).1
  · intro j
    have M := comp Complex.im Complex.continuous_im.measurable j
    apply (memLp_two_iff_integrable_sq_norm M).mpr
    apply bound.mono' (M.norm.pow 2)
    filter_upwards [ae_restrict_mem m] with y hy
    change ‖‖(u y j).im‖^2‖≤‖v (f y)‖^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,sq_abs,←same y hy]
    exact (actual_spin_component_squares_le_normSquare (u y) j).2

theorem actual_writeHilbert_native_ordinaryLocalL2_near
    (B : ActualSpinBorelPartition A) (F : ActualC30RMarkedSpinLift A)
    (v : M→ActualSpinHilbert) (vm : Measurable v) (weight : M→ℝ≥0) (wc : Continuous weight)
    (wp : ∀ x,0<weight x) (vL : MemLp v 2 (SpinWeightedMeasure A.volume weight))
    (p : M) {x : SpaceModel} (hx : x∈(A.chart p).target) :
    ∃ r : ℝ,0<r ∧ Metric.ball x r⊆(A.chart p).target ∧
      ActualNativeSpinLocalL2 (Metric.ball x r) (F.writtenSection (B.writeHilbert F v) p) := by
  let e := A.chart p
  let ρ := actualHorizontalChartDensity (A.metric p)
  let w := fun y=>(weight (e.symm y):ℝ)
  have pc : ContinuousAt ρ x := (A.chartDensity_continuousOn p).continuousAt (e.open_target.mem_nhds hx)
  have ec := e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hx)
  have wC : ContinuousAt w x := (NNReal.continuous_coe.comp wc).continuousAt.comp ec
  have a : 0<ρ x := Real.sqrt_pos.mpr (A.metricPositive p x hx)
  have b : 0<w x := by exact_mod_cast wp (e.symm x)
  have R : ∀ᶠ y in 𝓝 x,y∈e.target ∧ ρ x/2<ρ y ∧ w x/2<w y := by
    filter_upwards [e.open_target.eventually_mem hx,pc.eventually (Ioi_mem_nhds (show ρ x/2<ρ x by linarith)),
      wC.eventually (Ioi_mem_nhds (show w x/2<w x by linarith))] with y h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨r,r0,h⟩ := Metric.mem_nhds_iff.mp R
  refine ⟨r,r0,fun y hy=>(h hy).1,?_⟩
  exact B.actual_writeHilbert_native_ordinaryLocalL2 F v vm weight wc.measurable vL p
    Metric.isOpen_ball.measurableSet (fun y hy=>(h hy).1) (ρ x/2) (w x/2)
    (by positivity) (by positivity) (fun y hy=>(h hy).2.1.le) (fun y hy=>(h hy).2.2.le)

#print axioms actual_writeHilbert_native_ordinaryLocalL2
#print axioms actual_writeHilbert_native_ordinaryLocalL2_near
end ActualSpinBorelPartition
end
end EMClassification.Tod3.SpinClifford