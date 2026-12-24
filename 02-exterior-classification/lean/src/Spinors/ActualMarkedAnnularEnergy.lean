import integration_tod3.SpinActualMarkedCutoffPrice
import integration_tod3.SpinActualMarkedGlobalSmoothNull
import integration_tod3.SpinActualTailAnnulusPrice

/-! C30R L5035–46 for the true global marked Dirac: the
pointwise square cutoff estimate integrates over the actual
weighted T-to-2T annulus with no new regularity assumption. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinEnd SpinWeak SpinRegularization
open scoped Topology ContDiff BigOperators NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def markedRegularizedCutoffDiracEnergy (F : ActualC30RMarkedSpinLift A)
    (χ τ : M→ℝ) (ξ : ∀ x,F.PhysicalFiber x) (x : M) : ℝ :=
  F.squaredNorm (F.physicalDirac (F.actualSquaredCutoffTest χ ξ) x)/
    (f (F.squaredNorm (F.actualSquaredCutoffTest χ ξ x)) (τ x))^2

end ActualC30RMarkedSpinLift

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [Nonempty M] {A : ActualSpatialMetricAtlas M}

namespace ActualSpinBorelPartition

theorem actualMarked_cutoff_annular_energy_from_same_weighted_null
    (B : ActualSpinBorelPartition A) (F : ActualC30RMarkedSpinLift A)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (χ τ : M→ℝ) (χs : ActualC30RMarkedSpinLift.SmoothRealScalar A χ) (χk : HasCompactSupport χ)
    (τc : Continuous τ) (τ₀ : ∀ x,0<τ x)
    (ξ : ∀ x,F.PhysicalFiber x) (ξs : F.SmoothSection ξ) (null : F.physicalDirac ξ=F.realZero)
    (weight : M→ℝ≥0) (weightc : Continuous weight) (weight₀ : ∀ x,0<weight x)
    (U : MemLp (B.readHilbert F ξ) 2 (SpinWeightedMeasure A.volume weight))
    (W : Set M) (WM : MeasurableSet W) (WF : A.volume W≠⊤)
    (S : M→ℝ) (T C Q : ℝ) (T1 : 1≤T) (C₀ : 0≤C)
    (area : A.volume.real W≤C*T)
    (range : ∀ x∈W,T≤S x ∧ S x≤2*T)
    (weightread : ∀ x∈W,(weight x:ℝ)=((1+S x)^2)⁻¹)
    (grad : ∀ x∈W,dot (F.actualOwnScalarGradient χ x) (F.actualOwnScalarGradient χ x)≤(Q/T)^2)
    (off : ∀ x∉W,F.actualOwnScalarGradient χ x=0) :
    let e := F.markedRegularizedCutoffDiracEnergy χ τ ξ
    let m := fun x=>Real.sqrt (F.squaredNorm (ξ x))
    Integrable e A.volume ∧ 0≤(∫ x,e x ∂A.volume) ∧
      (∫ x,e x ∂A.volume)≤4*Q^2*Real.sqrt ((9*C/T)*(∫ x,(weight x:ℝ)*(m x)^2 ∂A.volume)) := by
  intro e m
  let ψ := F.actualSquaredCutoffTest χ ξ
  let w := fun x=>(weight x:ℝ)
  have T₀ : 0<T := zero_lt_one.trans_le T1
  have wM : Measurable w := (NNReal.continuous_coe.comp weightc).measurable
  have w₀ (x : M) : 0<w x := by exact_mod_cast weight₀ x
  have z₀ (v : ∀ x,F.PhysicalFiber x) (x : M) : 0≤F.squaredNorm (v x) := by
    rw [←B.readHilbert_norm_sq_same_fibre F v]
    positivity
  have ξc : Continuous (fun x=>F.squaredNorm (ξ x)) :=
    F.physical_squaredNorm_continuous_from_native_tests ξ (fun p i=>(ξs p i).continuousOn)
  have mc : Continuous m := Real.continuous_sqrt.comp ξc
  obtain ⟨ψs,_⟩ := F.actual_squaredCutoffTest_smooth_compact χ ξ χs χk ξs
  have parts (v : ∀ x,F.PhysicalFiber x) (Hv : F.SmoothSection v) :
      Continuous (fun x=>F.squaredNorm (v x)) :=
    F.physical_squaredNorm_continuous_from_native_tests v (fun p i=>(Hv p i).continuousOn)
  have ec : Continuous e := by
    have den : Continuous (fun x=>f (F.squaredNorm (ψ x)) (τ x)) :=
      Real.continuous_sqrt.comp (Real.continuous_sqrt.comp ((parts ψ ψs).add (τc.pow 2)))
    exact (parts (F.physicalDirac ψ) (F.physicalDirac_preserves_actual_smoothness ψs smooth)).div
      (den.pow 2) (fun x=>(sq_pos_of_pos (source_f_positive (z₀ ψ x) (τ₀ x))).ne')
  have up : Integrable (fun x=>w x*(m x)^2) A.volume := by
    have M := B.readHilbert_measurable_of_written_continuous F ξ (fun p i=>(ξs p i).continuousOn)
    have I := (memLp_two_iff_integrable_sq_norm M.stronglyMeasurable.aestronglyMeasurable).mp U
    have J := (integrable_withDensity_iff_integrable_coe_smul weightc.measurable).mp I
    convert J using 1
    funext x
    change w x*(Real.sqrt (F.squaredNorm (ξ x)))^2=w x*‖B.readHilbert F ξ x‖^2
    rw [Real.sq_sqrt (z₀ ξ x),B.readHilbert_norm_sq_same_fibre]
  have ep (x : M) : 0≤e x := div_nonneg (z₀ (F.physicalDirac ψ) x) (sq_nonneg _)
  have point (x : M) : e x≤4*dot (F.actualOwnScalarGradient χ x)
      (F.actualOwnScalarGradient χ x)*m x :=
    F.actual_squaredCutoffTest_dirac_price_of_same_null χ ξ χs ξs null x (τ x) (τ₀ x)
  have eps (x : M) (hx : x∈W) : e x≤(4*Q^2/T^2)*m x := by
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (grad x hx) (by norm_num : (0:ℝ)≤4))
        (Real.sqrt_nonneg (F.squaredNorm (ξ x)))
    refine (point x).trans (H.trans_eq ?_)
    rw [div_pow]
    ring
  have eoff (x : M) (hx : x∉W) : e x=0 := by
    have H := point x
    rw [off x hx] at H
    exact le_antisymm (by simpa [dot] using H) (ep x)
  obtain ⟨weightI,weightB⟩ := actual_tail_inverse_weight_mass A.volume W WM WF S w wM T C T1 area range weightread
  let ν := A.volume.restrict W
  obtain ⟨I,E⟩ := actual_annular_Dirac_energy_sqrt_price (μ:=ν) (m:=m) (e:=e)
    (D:=Q) T₀ w₀ wM mc.aestronglyMeasurable (fun _=>Real.sqrt_nonneg _) ec.aestronglyMeasurable
    ((ae_restrict_mem (μ:=A.volume) WM).mono (fun x hx=>⟨ep x,eps x hx⟩))
    (up.mono_measure Measure.restrict_le_self) weightI weightB
  have EI : W.indicator e=e := by
    funext x
    by_cases hx : x∈W
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,eoff x hx]
  have I' : Integrable e A.volume := by
    rw [←EI]
    exact (integrable_indicator_iff WM).mpr I
  have EE : (∫ x,e x ∂ν)=(∫ x,e x ∂A.volume) :=
    setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ eoff)
  have Aₙ : (∫ x,w x*(m x)^2 ∂ν)≤∫ x,w x*(m x)^2 ∂A.volume := by
    exact integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ (fun x=>mul_nonneg (w₀ x).le (sq_nonneg _))) up
  rw [EE] at E
  refine ⟨I',integral_nonneg ep,E.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left Aₙ (by positivity))) (by positivity)

#print axioms actualMarked_cutoff_annular_energy_from_same_weighted_null
end ActualSpinBorelPartition
end
end EMClassification.Tod3.SpinClifford
