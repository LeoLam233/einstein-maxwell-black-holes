import integration_tod3.SpinActualMarkedVanishingCutoff
import integration_tod3.SpinActualMarkedRegularizationIntegrable
import integration_tod3.SpinActualMarkedRegularizingSource
import integration_tod3.SpinActualMarkedNormalizedSpinor

/-! The complete right-hand spin-energy source of C30R is
small for the true compact tests: it includes the derivative of
the unchanged regularizer and the actual scalar-curvature term. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak SpinRegularization
open scoped Topology ContDiff BigOperators NNReal Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12500000

namespace ActualC30RFullCutoff

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def source (F : ActualC30RMarkedSpinLift A) (χ τ curvature : M→ℝ)
    (ξ : ∀ x,F.PhysicalFiber x) (x : M) : ℝ :=
  let ψ := F.actualSquaredCutoffTest χ ξ
  let a := 1/(F.markedPhysicalSpinRegularizer τ ψ x)^2
  let g := F.actualOwnScalarGradient τ x
  a*(2*F.squaredNorm (F.physicalDirac ψ x)+(4/3)*dot g g+curvature x/2*(τ x)^2)

theorem abs_source_le_positive_curvature_source
    (F : ActualC30RMarkedSpinLift A) (χ τ curvature : M→ℝ)
    (ξ : ∀ x,F.PhysicalFiber x) (x : M) :
    |source F χ τ curvature ξ x|≤source F χ τ (fun y=>|curvature y|) ξ x := by
  let ψ := F.actualSquaredCutoffTest χ ξ
  let a := 1/(F.markedPhysicalSpinRegularizer τ ψ x)^2
  let g := F.actualOwnScalarGradient τ x
  let P := 2*F.squaredNorm (F.physicalDirac ψ x)+(4/3)*dot g g
  have P₀ : 0≤P := add_nonneg (mul_nonneg (by norm_num) (F.actual_marked_squaredNorm_nonnegative _))
    (mul_nonneg (by norm_num) (ActualC30RMarkedSpinLift.actual_gradient_dot_nonnegative _))
  have ap : 0≤a := div_nonneg zero_le_one (sq_nonneg _)
  change |a*(P+curvature x/2*(τ x)^2)|≤a*(P+|curvature x|/2*(τ x)^2)
  rw [abs_mul,abs_of_nonneg ap]
  apply mul_le_mul_of_nonneg_left _ ap
  have q := abs_add_le P (curvature x/2*(τ x)^2)
  simpa only [abs_of_nonneg P₀,abs_mul,abs_div,abs_of_nonneg (sq_nonneg (τ x)),
    abs_of_nonneg (by norm_num : (0:ℝ)≤2)] using q

theorem source_continuous_same_physical_fields
    (F : ActualC30RMarkedSpinLift A) (χ τ curvature : M→ℝ)
    (ξ : ∀ x,F.PhysicalFiber x)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (C : Continuous curvature) (τc : Continuous τ)
    (τs : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x)
    (ψs : F.SmoothSection (F.actualSquaredCutoffTest χ ξ)) :
    Continuous (source F χ τ curvature ξ) := by
  let ψ := F.actualSquaredCutoffTest χ ξ
  let g := fun x=>dot (F.actualOwnScalarGradient τ x) (F.actualOwnScalarGradient τ x)
  let a := fun x=>1/(F.markedPhysicalSpinRegularizer τ ψ x)^2
  have D := F.physicalDirac_preserves_actual_smoothness ψs smooth
  have DC := F.physical_squaredNorm_continuous_from_native_tests (F.physicalDirac ψ)
    (fun p i=>(D p i).continuousOn)
  have UC := F.physical_squaredNorm_continuous_from_native_tests ψ (fun p i=>(ψs p i).continuousOn)
  have EC : Continuous (F.markedPhysicalSpinRegularizer τ ψ) :=
    Real.continuous_sqrt.comp (Real.continuous_sqrt.comp (UC.add (τc.pow 2)))
  have F₀ (x : M) : 0<F.markedPhysicalSpinRegularizer τ ψ x :=
    source_f_positive (F.actual_marked_squaredNorm_nonnegative _) (τ₀ x)
  have aC : Continuous a := continuous_const.div (EC.pow 2) (fun x=>(sq_pos_of_pos (F₀ x)).ne')
  have gC : Continuous g := by
    have q := (F.actualPhysicalScalarGradientLength_continuous τ τs).pow 2
    have EQ : (fun x=>(F.physicalScalarGradientLength τ x)^2)=g := by
      funext x
      exact Real.sq_sqrt (ActualC30RMarkedSpinLift.actual_gradient_dot_nonnegative _)
    exact EQ ▸ q
  exact aC.mul (((DC.const_mul 2).add (gC.const_mul (4/3))).add ((C.div_const 2).mul (τc.pow 2)))

end ActualC30RFullCutoff

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M]
  [T2Space M] [LocallyCompactSpace M] {A : ActualSpatialMetricAtlas M}

namespace ActualSpinEndHeightCover

theorem actual_same_compact_sequence_full_spin_source_tends_zero
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (B : ActualSpinBorelPartition A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (b C : ℝ)
    (native : ∀ i x,x∈D.tail i→2<D.depth i x→
      ∃ p,∃ _ : x∈(A.chart p).source,
        let g := F.nativeScalarGradient p (D.depth i ∘ (A.chart p).symm) (A.chart p x)
        dot g g≤b^2)
    (endVol : ∀ (i : I) (k : ℕ),A.volume {x : M | x∈D.tail i ∧ D.depth i x∈Icc (k:ℝ) ((k:ℝ)+1)}
      ≤ENNReal.ofReal C)
    (ξ : ∀ x,F.PhysicalFiber x) (ξs : F.SmoothSection ξ) (null : F.physicalDirac ξ=F.realZero)
    (L : MemLp (B.readHilbert F ξ) 2 (SpinWeightedMeasure A.volume D.markedWeight))
    (R : M→ℝ) (Rc : Continuous R) (R₀ : ℝ) (R₀p : 0≤R₀) (Rb : ∀ x,|R x|≤R₀) :
    let G := fun n=>ActualC30RFullCutoff.source F (D.markedCutoff n) (D.markedRegularizer n) R ξ
    (∀ n,Integrable (G n) A.volume) ∧
      Tendsto (fun n=>∫ x,|G n x| ∂A.volume) atTop (𝓝 0) := by
  intro G
  let w := fun x=>(D.markedWeight x:ℝ)
  let eps := fun n=>(actualC30RSpinCutoffScale n)⁻¹
  let E := fun n=>F.markedRegularizedCutoffDiracEnergy (D.markedCutoff n) (D.markedRegularizer n) ξ
  let F₀ := D.markedPhysicalRegularizationDensity F
  let bound := fun n x=>2*E n x+(2+R₀)*eps n*F₀ x
  have wS := D.markedWeight_written_smooth inverse
  have εp (n : ℕ) : 0<eps n := by unfold eps actualC30RSpinCutoffScale; positivity
  obtain ⟨H,_,Elim⟩ := D.actual_wide_cutoff_annihilator_source_vanishes F B inverse smooth b C native endVol
    ξ ξs null L
  have rI := D.actual_marked_physical_regularization_density_integrable F inverse b C native endVol
  have φ (n : ℕ) (x : M) : |G n x|≤bound n x := by
    have K := ActualC30RFullCutoff.abs_source_le_positive_curvature_source F (D.markedCutoff n)
      (D.markedRegularizer n) R ξ x
    exact K.trans (F.actual_marked_regularizing_source_same_scalar_density
      (D.markedCutoff n) w (fun x=>|R x|) ξ (eps n) R₀ (εp n) R₀p wS D.markedWeight_positive Rb x)
  have bI (n : ℕ) : Integrable (bound n) A.volume :=
    ((H n).2.2.const_mul 2).add (rI.const_mul ((2+R₀)*eps n))
  have GI (n : ℕ) : Integrable (G n) A.volume := by
    have τC : Continuous (D.markedRegularizer n) :=
      continuous_const.mul (NNReal.continuous_coe.comp D.markedWeight_continuous)
    have τS : ActualC30RMarkedSpinLift.SmoothRealScalar A (D.markedRegularizer n) :=
      fun p=>contDiffOn_const.mul (wS p)
    have Gc := ActualC30RFullCutoff.source_continuous_same_physical_fields F
      (D.markedCutoff n) (D.markedRegularizer n) R ξ smooth Rc τC τS
        (D.actual_markedRegularizer_positive n) (H n).1
    exact (bI n).mono' Gc.aestronglyMeasurable
      (ae_of_all _ (fun y=>by simpa only [Real.norm_eq_abs] using φ n y))
  have εL : Tendsto eps atTop (𝓝 0) := tendsto_inv_atTop_zero.comp actual_c30r_spin_cutoffScale_escapes
  have bL : Tendsto (fun n=>∫ x,bound n x ∂A.volume) atTop (𝓝 0) := by
    have I (n : ℕ) : (∫ x,bound n x ∂A.volume)=2*(∫ x,E n x ∂A.volume)+(2+R₀)*eps n*(∫ x,F₀ x ∂A.volume) := by
      unfold bound
      rw [integral_add ((H n).2.2.const_mul 2) (rI.const_mul _),integral_const_mul,integral_const_mul]
    simp_rw [I]
    simpa only [mul_zero,zero_mul,add_zero] using
      (Elim.const_mul 2).add ((εL.const_mul (2+R₀)).mul_const (∫ x,F₀ x ∂A.volume))
  refine ⟨GI,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bL ?_ ?_⟩
  · exact Eventually.of_forall (fun n=>integral_nonneg (fun x=>abs_nonneg (G n x)))
  · exact Eventually.of_forall (fun n=>integral_mono (GI n).abs (bI n) (φ n))

#print axioms actual_same_compact_sequence_full_spin_source_tends_zero
end ActualSpinEndHeightCover
end
end EMClassification.Tod3.SpinEnd
