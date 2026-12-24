import integration_tod3.SpinActualMarkedWeightedDirac
import integration_tod3.SpinActualMarkedDiracLinear

/-! The image in the physical weighted L² space is the actual
image of the original compact smooth spin tests. A vector in its
orthogonal complement pairs to zero against the same physical D
in the original unweighted measure. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinWeak
open scoped Topology ContDiff BigOperators Matrix NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9500000

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
  {A : ActualSpatialMetricAtlas M}

namespace ActualSpinBorelPartition

theorem actual_spinHilbertOf_add (z w : Spin) :
    actualSpinHilbertOf (z+w)=actualSpinHilbertOf z+actualSpinHilbertOf w := by
  apply (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin 4)).injective
  funext i
  fin_cases i <;> rfl

theorem actual_spinHilbertOf_smul (c : ℝ) (z : Spin) :
    actualSpinHilbertOf (c • z)=c • actualSpinHilbertOf z := by
  apply (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin 4)).injective
  rw [map_smul]
  simp only [actualSpinHilbertOf,ContinuousLinearEquiv.apply_symm_apply]
  funext i
  fin_cases i <;> simp [Pi.smul_apply,Complex.real_smul,Complex.mul_re,Complex.mul_im]

theorem readHilbert_sectionAdd (B : ActualSpinBorelPartition A)
    (F : ActualC30RMarkedSpinLift A) (s t : ∀ x,F.PhysicalFiber x) (x : M) :
    B.readHilbert F (F.sectionAdd s t) x=B.readHilbert F s x+B.readHilbert F t x := by
  unfold readHilbert
  rw [F.read_sectionAdd,actual_spinHilbertOf_add]

theorem readHilbert_sectionScale (B : ActualSpinBorelPartition A)
    (F : ActualC30RMarkedSpinLift A) (c : ℝ) (s : ∀ x,F.PhysicalFiber x) (x : M) :
    B.readHilbert F (F.sectionScale c s) x=c • B.readHilbert F s x := by
  unfold readHilbert
  rw [F.read_sectionScale,actual_spinHilbertOf_smul]

theorem readHilbert_sectionZero (B : ActualSpinBorelPartition A)
    (F : ActualC30RMarkedSpinLift A) (x : M) : B.readHilbert F F.realZero x=0 := by
  unfold readHilbert
  rw [F.read_realZero]
  apply (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin 4)).injective
  rw [map_zero]
  simp only [actualSpinHilbertOf,ContinuousLinearEquiv.apply_symm_apply]
  funext a
  fin_cases a <;> rfl

variable [BorelSpace M] [SecondCountableTopology M] [T2Space M] [LocallyCompactSpace M] [Nonempty M]

def actualWeightedDiracRange (B : ActualSpinBorelPartition A)
    (F : ActualC30RMarkedSpinLift A)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (weight : M→ℝ≥0) (wc : Continuous weight) (pos : ∀ x,0<weight x) :
    Submodule ℝ (SpinWeightedL2 ActualSpinHilbert A.volume (fun x=>(weight x)⁻¹)) where
  carrier := {v | ∃ s : ∀ x,F.PhysicalFiber x,
    ∃ (H : F.SmoothSection s) (K : IsCompact (F.sectionSupport s)),
      B.actualWeightedDiracValue F s H K smooth weight wc pos=v}
  zero_mem' := by
    obtain ⟨H,K⟩ := F.physical_zero_smooth_compact
    refine ⟨F.realZero,H,K,?_⟩
    apply Lp.ext
    filter_upwards [B.actualWeightedDiracValue_reads_same_physical_spinor F _ H K smooth weight wc pos,
      Lp.coeFn_zero ActualSpinHilbert 2 (SpinWeightedMeasure A.volume (fun x=>(weight x)⁻¹))] with x h z
    rw [h,F.physicalDirac_zero,B.readHilbert_sectionZero,z]
    rfl
  add_mem' := by
    rintro v w ⟨s,Hs,Ks,rfl⟩ ⟨t,Ht,Kt,rfl⟩
    obtain ⟨H,K⟩ := F.physical_add_smooth_compact Hs Ht Ks Kt
    refine ⟨F.sectionAdd s t,H,K,?_⟩
    apply Lp.ext
    filter_upwards [B.actualWeightedDiracValue_reads_same_physical_spinor F _ H K smooth weight wc pos,
      B.actualWeightedDiracValue_reads_same_physical_spinor F s Hs Ks smooth weight wc pos,
      B.actualWeightedDiracValue_reads_same_physical_spinor F t Ht Kt smooth weight wc pos,
      Lp.coeFn_add (B.actualWeightedDiracValue F s Hs Ks smooth weight wc pos)
        (B.actualWeightedDiracValue F t Ht Kt smooth weight wc pos)] with x hv hs ht ha
    simp only [Pi.add_apply] at ha
    rw [hv,ha,hs,ht,F.physicalDirac_sectionAdd (F.smooth_is_C1 Hs) (F.smooth_is_C1 Ht),
      B.readHilbert_sectionAdd]
  smul_mem' := by
    rintro c v ⟨s,Hs,Ks,rfl⟩
    obtain ⟨H,K⟩ := F.physical_smul_smooth_compact c Hs Ks
    refine ⟨F.sectionScale c s,H,K,?_⟩
    apply Lp.ext
    filter_upwards [B.actualWeightedDiracValue_reads_same_physical_spinor F _ H K smooth weight wc pos,
      B.actualWeightedDiracValue_reads_same_physical_spinor F s Hs Ks smooth weight wc pos,
      Lp.coeFn_smul c (B.actualWeightedDiracValue F s Hs Ks smooth weight wc pos)] with x hv hs hm
    simp only [Pi.smul_apply] at hm
    rw [hv,hm,hs,F.physicalDirac_sectionScale (F.smooth_is_C1 Hs) c,B.readHilbert_sectionScale]

theorem actualWeightedDiracRange_orthogonal_reads_ordinary_true_tests
    (B : ActualSpinBorelPartition A) (F : ActualC30RMarkedSpinLift A)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (weight : M→ℝ≥0) (wc : Continuous weight) (pos : ∀ x,0<weight x)
    (g : SpinWeightedL2 ActualSpinHilbert A.volume (fun x=>(weight x)⁻¹))
    (ann : g∈(B.actualWeightedDiracRange F smooth weight wc pos)ᗮ)
    (s : ∀ x,F.PhysicalFiber x) (H : F.SmoothSection s) (K : IsCompact (F.sectionSupport s)) :
    (∫ x,inner ℝ (spinWeightedDualRead A.volume weight g x) (B.readHilbert F (F.physicalDirac s) x) ∂A.volume)=0 := by
  let T := B.actualWeightedDiracValue F s H K smooth weight wc pos
  have hT : T∈B.actualWeightedDiracRange F smooth weight wc pos := ⟨s,H,K,rfl⟩
  have E := (Submodule.mem_orthogonal' _ g).mp ann T hT
  have back : A.volume≪SpinWeightedMeasure A.volume (fun x=>(weight x)⁻¹) := by
    have pm : Measurable (fun x=>(weight x)⁻¹) := wc.measurable.inv
    apply withDensity_absolutelyContinuous' pm.coe_nnreal_ennreal.aemeasurable
    refine ae_of_all _ (fun x=>?_ )
    exact_mod_cast inv_ne_zero (pos x).ne'
  rw [actual_spinWeightedDualRead_pair A.volume weight wc.measurable g T] at E
  refine (integral_congr_ae ?_).trans E
  have same := back.ae_le (B.actualWeightedDiracValue_reads_same_physical_spinor F s H K smooth weight wc pos)
  filter_upwards [same] with x hx
  rw [←hx]

#print axioms actualWeightedDiracRange
#print axioms actualWeightedDiracRange_orthogonal_reads_ordinary_true_tests
end ActualSpinBorelPartition
end
end EMClassification.Tod3.SpinClifford