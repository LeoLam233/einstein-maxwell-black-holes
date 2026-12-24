import integration_tod3.SpinActualGrowingSeedCorrection
import integration_tod3.SpinActualGrowingRimPhysicalLimit
import integration_tod3.SpinActualMarkedGrowingNativeDiracReceipt

/-! Compact Dirac corrections alter neither the actual far growing
trace nor the genuine Dirac germ, on the original end or on the
other ends. The past choice of a cutoff is irrelevant to this
claim; only compactness of the physical correction is used. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory SpinClifford SpinWeak
open scoped Topology ContDiff NNReal Manifold InnerProductSpace ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_marked_sectionAdd_agrees_off_real_compact_correction
    (F : ActualC30RMarkedSpinLift A) (ψ η : ∀ x,F.PhysicalFiber x)
    {x : M} (off : x∉F.sectionSupport η) : F.sectionAdd ψ η x=ψ x := by
  have η0 : η x=F.realZero x := not_ne_iff.mp (fun bad=>off (subset_closure bad))
  let c : ActualC30RMarkedSpinLift.WrittenChart A x := ⟨x,A.memSource x⟩
  apply (F.chartEquiv c).injective
  change F.read c (F.sectionAdd ψ η x)=F.read c (ψ x)
  rw [F.read_sectionAdd,η0,F.read_realZero,add_zero]

theorem actual_marked_corrected_growth_same_far_dirac_fibre
    (F : ActualC30RMarkedSpinLift A) (ψ η : ∀ x,F.PhysicalFiber x)
    (Ψ : F.SmoothSection ψ) (Z : F.SmoothSection η)
    {x : M} (off : x∉F.sectionSupport η) :
    F.physicalDirac (F.sectionAdd ψ η) x=F.physicalDirac ψ x := by
  rw [F.physicalDirac_sectionAdd (F.smooth_is_C1 Ψ) (F.smooth_is_C1 Z)]
  exact actual_marked_sectionAdd_agrees_off_real_compact_correction F _ _
    (fun h=>off (F.physicalDirac_does_not_expand_support η h))

variable {I : Type*} [Fintype I] [ChartedSpace SpaceModel M]

theorem ActualSpinEndHeightCover.actual_growing_correction_stays_same_along_every_marked_end
    (D : ActualSpinEndHeightCover M I)
    (F : ActualC30RMarkedSpinLift A) (ψ η : ∀ x,F.PhysicalFiber x)
    (Ψ : F.SmoothSection ψ) (Z : F.SmoothSection η)
    (K : IsCompact (F.sectionSupport η)) (i : I) :
    ∀ᶠ x in D.markedEndFilter i,
      F.sectionAdd ψ η x=ψ x ∧ F.physicalDirac (F.sectionAdd ψ η) x=F.physicalDirac ψ x := by
  obtain ⟨R,H⟩ := (K.image D.height_smooth.continuous).bddAbove
  apply (D.eventually_on_same_marked_end i _).2
  refine ⟨max 3 (R+1),fun x hx hD=>?_⟩
  have E : D.height x=D.depth i x := by
    rw [D.height_on_end i hx,actual_spin_depth_profile_far _ ((by norm_num : (2:ℝ)≤3).trans
      ((le_max_left _ _).trans hD))]
  have off : x∉F.sectionSupport η := fun h=>by
    have D₀ := H (show D.height x∈D.height '' F.sectionSupport η from ⟨x,h,rfl⟩)
    rw [E] at D₀
    have Z₀ := (le_max_right (3:ℝ) (R+1)).trans hD
    linarith only [D₀,Z₀]
  exact ⟨actual_marked_sectionAdd_agrees_off_real_compact_correction F ψ η off,
    actual_marked_corrected_growth_same_far_dirac_fibre F ψ η Ψ Z off⟩

variable [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [T2Space M] [LocallyCompactSpace M]

theorem ActualSpinEndHeightCover.actual_growing_same_seed_complete_small_error_sequence
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A) (B : ActualSpinBorelPartition A)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (dense : (B.actualWeightedDiracRange F smooth D.markedWeight
      D.markedWeight_continuous D.markedWeight_positive).topologicalClosure=⊤)
    (ψ₀ : ∀ x,F.PhysicalFiber x) (S₀ : F.SmoothSection ψ₀)
    (src : MemLp (B.readHilbert F (F.physicalDirac ψ₀)) 2
      (SpinWeightedMeasure A.volume (fun x=>(D.markedWeight x)⁻¹))) :
    let ε := fun n : ℕ=>((n:ℝ)+1)⁻¹
    ∃ η : ℕ→(∀ x,F.PhysicalFiber x),
      let ψ := fun n=>F.sectionAdd ψ₀ (η n)
      let ν := SpinWeightedMeasure A.volume (fun x=>(D.markedWeight x)⁻¹)
      let f := fun n=>B.readHilbert F (F.physicalDirac (ψ n))
      (∀ n,F.SmoothSection (η n) ∧ IsCompact (F.sectionSupport (η n))) ∧
      (∀ n,MemLp (f n) 2 ν ∧ (∫ x,‖f n x‖^2 ∂ν)≤(ε n)^2) ∧
      (∀ n i,∀ᶠ x in D.markedEndFilter i,ψ n x=ψ₀ x ∧
        F.physicalDirac (ψ n) x=F.physicalDirac ψ₀ x) ∧
      Tendsto ε atTop (𝓝 0) := by
  intro ε
  have P (n : ℕ) : 0<ε n := by unfold ε; positivity
  choose η s K v using (fun n=>D.actual_growing_seed_compact_correction_same_weighted_dirac
    F B smooth dense ψ₀ S₀ src (ε n) (P n))
  refine ⟨η,fun n=>⟨s n,K n⟩,fun n=>⟨(v n).1,(v n).2.le⟩,fun n i=>?_ ,?_⟩
  · exact D.actual_growing_correction_stays_same_along_every_marked_end F ψ₀ (η n) S₀ (s n) (K n) i
  · apply tendsto_inv_atTop_zero.comp
    apply Filter.tendsto_atTop.mpr
    intro R
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop R] with n hn
    change R≤(n:ℝ)+1
    linarith only [hn]

#print axioms actual_marked_sectionAdd_agrees_off_real_compact_correction
#print axioms actual_marked_corrected_growth_same_far_dirac_fibre
#print axioms ActualSpinEndHeightCover.actual_growing_correction_stays_same_along_every_marked_end
#print axioms ActualSpinEndHeightCover.actual_growing_same_seed_complete_small_error_sequence
end
end EMClassification.Tod3.SpinEnd