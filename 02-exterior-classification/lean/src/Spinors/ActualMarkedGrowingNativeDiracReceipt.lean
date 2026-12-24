import integration_tod3.SpinActualMarkedGrowingSeedConstruction
import integration_tod3.SpinActualGrowingWeightedAnnuli
import integration_tod3.SpinActualGrowingSeedCorrection

/-! The growing section's real weighted Dirac norm is read
from the same native chart equation. On the complement of its
actual support the differentiated section is genuinely zero.
Both statements concern physical fibre values, not new tests. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Matrix SpinClifford RestHarmonic SpinWeak
open scoped Topology ContDiff BigOperators Matrix Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_marked_dirac_physical_norm_reads_unoriented_native
    (F : ActualC30RMarkedSpinLift A) (ψ : ∀ x,F.PhysicalFiber x)
    (Ψ : F.SmoothSection ψ) (p : M) (y : SpaceModel) (hy : y∈(A.chart p).target)
    (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (sym : ∀ y∈(A.chart p).target,∀ a b,A.metric p y a b=A.metric p y b a)
    (pos : ∀ y∈(A.chart p).target,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (mark : F.coframe p=ᶠ[𝓝 y](fun z=>actualPhysicalOrientedSpinCoframe σ (A.metric p z)))
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k)) :
    let z := markedSpinWrittenUnoriented F ψ p σ
    F.squaredNorm (F.physicalDirac ψ ((A.chart p).symm y))=
      sqSpin (actualNativeCovariantDirac (A.metric p) z y) := by
  intro z
  let Q := actualSpinSignQuaternion σ
  have Qu := (actual_spin_sign_quaternion_reads_oriented_rotation σ hσ).1
  have inv (v : SpaceModel) : nativeSpinQAction Q (z v)=F.writtenSection ψ p v :=
    (actual_c30r_spin_quaternion_inverse_action Q Qu (F.writtenSection ψ p v)).1
  have zs (a : Fin 2) : ContDiffOn ℝ ∞ (fun v=>z v a) (A.chart p).target :=
    actual_native_spin_quaternion_action_is_smooth (fun _=>nativeSpinQConj Q)
      (F.writtenSection ψ p) contDiffOn_const (fun _=>contDiffOn_const) (Ψ p) a
  have zd (a : Fin 2) : DifferentiableAt ℝ (fun v=>z v a) y :=
    ((zs a y hy).contDiffAt ((A.chart p).open_target.mem_nhds hy)).differentiableAt (by simp)
  have Eq := F.actual_marked_Dirac_matches_native_in_constant_orientation_germ p hy σ hσ sym pos mark z zd
  change F.chartDirac p (fun v=>nativeSpinQAction Q (z v)) y=
    σ • nativeSpinQAction Q (actualNativeCovariantDirac (A.metric p) z y) at Eq
  rw [show (fun v=>nativeSpinQAction Q (z v))=F.writtenSection ψ p from funext inv] at Eq
  rw [F.squaredNorm_writtenSection (F.physicalDirac ψ) p y hy,
    F.physicalDirac_writtenSection_is_actual_written_operator ψ smooth (F.smooth_is_C1 Ψ) p hy,Eq]
  have scale (v : Spin) : sqSpin (σ • v)=sqSpin v := by
    rcases hσ with q|q
    · rw [q,one_smul]
    · rw [q]
      spin_components
  rw [scale,actual_c30r_spin_quaternion_norm,Qu,one_mul]

theorem actual_marked_growing_seed_dirac_same_conformal_germ
    (F : ActualC30RMarkedSpinLift A) (ψ : ∀ x,F.PhysicalFiber x)
    (Ψ : F.SmoothSection ψ) (p : M) (y : SpaceModel) (hy : y∈(A.chart p).target)
    (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (sym : ∀ y∈(A.chart p).target,∀ a b,A.metric p y a b=A.metric p y b a)
    (pos : ∀ y∈(A.chart p).target,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (mark : F.coframe p=ᶠ[𝓝 y](fun z=>actualPhysicalOrientedSpinCoframe σ (A.metric p z)))
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (Λ : SpaceModel→ℝ)
    (grow : markedSpinWrittenUnoriented F ψ p σ=ᶠ[𝓝 y] actualNativeGrowingSpin Λ) :
    let L := F.squaredNorm (F.physicalDirac ψ ((A.chart p).symm y))
    L=sqSpin (actualNativeCovariantDirac (A.metric p) (actualNativeGrowingSpin Λ) y) ∧
    F.squaredNorm (ψ ((A.chart p).symm y))=(Λ y)^2 := by
  intro L
  refine ⟨?_,?_⟩
  · rw [show L=_ from actual_marked_dirac_physical_norm_reads_unoriented_native F ψ Ψ p y hy σ hσ sym pos mark smooth,
      actual_native_Dirac_spinor_germ _ _ _ _ grow]
  · rw [←actual_marked_unoriented_spin_reads_same_growing_square F ψ p y hy σ hσ,
      grow.eq_of_nhds,actual_native_growing_spin_squared_norm]

theorem actual_marked_weighted_ordinary_norm_from_integrable_real_square
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
    (F : ActualC30RMarkedSpinLift A) (B : ActualSpinBorelPartition A)
    (ψ : ∀ x,F.PhysicalFiber x) (Ψ : F.SmoothSection ψ)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (weight : M→NNReal) (weightm : Measurable weight)
    (I : Integrable (fun x=>((weight x:ℝ)⁻¹)*F.squaredNorm (F.physicalDirac ψ x)) A.volume) :
    MemLp (B.readHilbert F (F.physicalDirac ψ)) 2 (SpinWeightedMeasure A.volume (fun x=>(weight x)⁻¹)) := by
  let s := F.physicalDirac ψ
  let ν := SpinWeightedMeasure A.volume (fun x=>(weight x)⁻¹)
  have S := F.physicalDirac_preserves_actual_smoothness Ψ smooth
  have mm : Measurable (B.readHilbert F s) :=
    B.readHilbert_measurable_of_written_continuous F s (fun p i=>(S p i).continuousOn)
  apply (memLp_two_iff_integrable_sq_norm (μ:=ν) mm.aestronglyMeasurable).2
  refine Integrable.congr ?_ (Eventually.of_forall fun x=>(B.readHilbert_norm_sq_same_fibre F s x).symm)
  apply (integrable_withDensity_iff_integrable_coe_smul weightm.inv).2
  simpa only [s,NNReal.smul_def,Pi.inv_apply,NNReal.coe_inv,smul_eq_mul] using I

#print axioms actual_marked_dirac_physical_norm_reads_unoriented_native
#print axioms actual_marked_growing_seed_dirac_same_conformal_germ
#print axioms actual_marked_weighted_ordinary_norm_from_integrable_real_square
end
end EMClassification.Tod3.SpinEnd