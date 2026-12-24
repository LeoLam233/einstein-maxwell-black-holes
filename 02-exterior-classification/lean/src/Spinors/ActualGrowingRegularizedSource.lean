import integration_tod3.SpinActualGrowingSeedCorrection
import integration_tod3.SpinActualMarkedFullSourceVanishes
import integration_tod3.SpinActualMarkedPhysicalEnergyBook

/-! The growing correction's actual L²(ω⁻¹) budget gives the same
regularized spin-book source estimate O(ε), with the real curvature
and actual h-gradient of ω. This does not treat the growing spinor
as compactly supported when controlling its far boundary. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak RestHarmonic SpinRegularization SwitchedFlux
open scoped Topology ContDiff BigOperators NNReal Manifold ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_growing_same_spin_book_source_cost
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A) (B : ActualSpinBorelPartition A)
    (inverse : ∀ p,ContMDiffOn CutModel CutModel ∞ (A.chart p).symm (A.chart p).target)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (ψ : ∀ x,F.PhysicalFiber x) (Ψ : F.SmoothSection ψ)
    (R : M→ℝ) (Rc : Continuous R) (R₀ : ℝ) (R₀p : 0≤R₀) (Rb : ∀ x,|R x|≤R₀)
    (ΛI : Integrable (D.markedPhysicalRegularizationDensity F) A.volume)
    (ε : ℝ) (ε₀ : 0<ε)
    (L : MemLp (B.readHilbert F (F.physicalDirac ψ)) 2
      (SpinWeightedMeasure A.volume (fun x=>(D.markedWeight x)⁻¹)))
    (Derr : (∫ x,‖B.readHilbert F (F.physicalDirac ψ) x‖^2
      ∂(SpinWeightedMeasure A.volume (fun x=>(D.markedWeight x)⁻¹)))≤ε^2) :
    let τ := fun x=>ε*(D.markedWeight x:ℝ)
    let S := F.markedSameSpinBookSource τ R ψ
    Integrable S A.volume ∧
      (∫ x,|S x| ∂A.volume)≤ε*(2+(2+R₀)*(∫ x,D.markedPhysicalRegularizationDensity F x ∂A.volume)) := by
  intro τ S
  let w := fun x=>(D.markedWeight x:ℝ)
  let Q := fun x=>F.squaredNorm (F.physicalDirac ψ x)
  let ν := SpinWeightedMeasure A.volume (fun x=>(D.markedWeight x)⁻¹)
  let E := F.markedRegularizedCutoffDiracEnergy (fun _=>1) τ ψ
  let G := D.markedPhysicalRegularizationDensity F
  let upper := fun x=>(w x)⁻¹*Q x
  have one : F.actualSquaredCutoffTest (fun _=>1) ψ=ψ := by
    funext x
    unfold ActualC30RMarkedSpinLift.actualSquaredCutoffTest
    simp only [one_pow]
    let i : ActualC30RMarkedSpinLift.WrittenChart A x := ⟨x,A.memSource x⟩
    apply (F.chartEquiv i).injective
    change F.read i (F.sectionScale (1:ℝ) ψ x)=F.read i (ψ x)
    rw [F.read_sectionScale,one_smul]
  have wS := D.markedWeight_written_smooth inverse
  have w₀ (x : M) : 0<w x := D.markedWeight_positive x
  have τ₀ (x : M) : 0<τ x := mul_pos ε₀ (w₀ x)
  have τC : Continuous τ := continuous_const.mul (NNReal.continuous_coe.comp D.markedWeight_continuous)
  have τS : ActualC30RMarkedSpinLift.SmoothRealScalar A τ :=
    fun p=>contDiffOn_const.mul (wS p)
  have srcEq : S=ActualC30RFullCutoff.source F (fun _=>1) τ R ψ := by
    funext x
    unfold S ActualC30RFullCutoff.source ActualC30RMarkedSpinLift.markedSameSpinBookSource
    rw [one]
  have Eread (x : M) : E x=Q x/(F.markedPhysicalSpinRegularizer τ ψ x)^2 := by
    unfold E ActualC30RMarkedSpinLift.markedRegularizedCutoffDiracEnergy
    rw [one]
    rfl
  have SrcC : Continuous S := by
    rw [srcEq]
    exact ActualC30RFullCutoff.source_continuous_same_physical_fields F (fun _=>1)
      τ R ψ smooth Rc τC τS τ₀ (one.symm ▸ Ψ)
  have fD := F.physicalDirac_preserves_actual_smoothness Ψ smooth
  have Qc : Continuous Q := F.physical_squaredNorm_continuous_from_native_tests _ (fun p i=>(fD p i).continuousOn)
  have QI : Integrable Q ν := by
    have J := (memLp_two_iff_integrable_sq_norm L.aestronglyMeasurable).mp L
    refine J.congr (Eventually.of_forall fun x=>?_ )
    exact B.readHilbert_norm_sq_same_fibre F (F.physicalDirac ψ) x
  have wm : Measurable (fun x=>(D.markedWeight x)⁻¹) := D.markedWeight_continuous.measurable.inv
  have UI : Integrable upper A.volume := by
    have u := (integrable_withDensity_iff_integrable_coe_smul wm).mp QI
    simpa [upper,w,NNReal.smul_def] using u
  have UF : (∫ x,upper x ∂A.volume)=∫ x,Q x ∂ν := by
    symm
    exact integral_withDensity_eq_integral_smul wm _
  have Ul : (∫ x,upper x ∂A.volume)≤ε^2 := by
    rw [UF]
    convert Derr using 1
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>(B.readHilbert_norm_sq_same_fibre F (F.physicalDirac ψ) x).symm
  have Ep (x : M) : 0≤E x := by
    rw [Eread]
    exact div_nonneg (F.actual_marked_squaredNorm_nonnegative _) (sq_nonneg _)
  have Es (x : M) : E x≤ε⁻¹*upper x := by
    rw [Eread]
    have h : τ x≤(F.markedPhysicalSpinRegularizer τ ψ x)^2 := by
      unfold ActualC30RMarkedSpinLift.markedPhysicalSpinRegularizer
      rw [source_f_square]
      calc
        τ x=Real.sqrt ((τ x)^2) := (Real.sqrt_sq (τ₀ x).le).symm
        _≤_ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (F.actual_marked_squaredNorm_nonnegative _))
    have J := div_le_div_of_nonneg_left (F.actual_marked_squaredNorm_nonnegative (F.physicalDirac ψ x)) (τ₀ x) h
    refine J.trans_eq ?_
    change Q x/τ x=ε⁻¹*upper x
    unfold upper τ
    change Q x/(ε*w x)=ε⁻¹*((w x)⁻¹*Q x)
    field_simp [ε₀.ne',(w₀ x).ne']
  have Econt : Continuous E := by
    have Reg : Continuous (F.markedPhysicalSpinRegularizer τ ψ) :=
      Real.continuous_sqrt.comp (Real.continuous_sqrt.comp
        ((F.physical_squaredNorm_continuous_from_native_tests ψ (fun p i=>(Ψ p i).continuousOn)).add (τC.pow 2)))
    have a := Qc.div (Reg.pow 2) (fun x=>(sq_pos_of_pos
      (source_f_positive (F.actual_marked_squaredNorm_nonnegative (ψ x)) (τ₀ x))).ne')
    exact a.congr (fun x=>(Eread x).symm)
  have Ei : Integrable E A.volume := (UI.const_mul ε⁻¹).mono' Econt.aestronglyMeasurable
    (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (Ep x)]; exact Es x)
  have Eb : (∫ x,E x ∂A.volume)≤ε := by
    calc
      _≤∫ x,ε⁻¹*upper x ∂A.volume := integral_mono Ei (UI.const_mul _) Es
      _=ε⁻¹*(∫ x,upper x ∂A.volume) := integral_const_mul _ _
      _≤ε⁻¹*ε^2 := mul_le_mul_of_nonneg_left Ul (inv_nonneg.mpr ε₀.le)
      _=ε := by field_simp [ε₀.ne']
  have P (x : M) : |S x|≤2*E x+(2+R₀)*ε*G x := by
    rw [srcEq]
    have A := ActualC30RFullCutoff.abs_source_le_positive_curvature_source F (fun _=>1) τ R ψ x
    exact A.trans (F.actual_marked_regularizing_source_same_scalar_density (fun _=>1) w
      (fun y=>|R y|) ψ ε R₀ ε₀ R₀p wS w₀ Rb x)
  have I : Integrable (fun x=>2*E x+(2+R₀)*ε*G x) A.volume :=
    (Ei.const_mul 2).add (ΛI.const_mul ((2+R₀)*ε))
  have SI : Integrable S A.volume := I.mono' SrcC.aestronglyMeasurable
    (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs]; exact P x)
  refine ⟨SI,(integral_mono SI.abs I P).trans ?_⟩
  rw [integral_add (Ei.const_mul 2) (ΛI.const_mul _),integral_const_mul,integral_const_mul]
  have Ne := mul_le_mul_of_nonneg_left Eb (by norm_num : (0:ℝ)≤2)
  linarith only [Ne]

#print axioms ActualSpinEndHeightCover.actual_growing_same_spin_book_source_cost
end
end EMClassification.Tod3.SpinEnd