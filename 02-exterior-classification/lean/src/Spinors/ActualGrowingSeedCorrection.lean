import integration_tod3.SpinActualMarkedWeightedDiracDensity
import integration_tod3.SpinActualGrowingWeightedAnnuli
import integration_tod3.SpinActualPeriodCellPoincare

/-! From compact Dirac range density, correct one actual growing
physical seed. Each correction is an actual compact smooth section;
the weighted residual and its squared budget are read for the same
sum of physical spinors, not an abstract chosen Hilbert vector. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinWeak RestHarmonic
open scoped Topology ContDiff NNReal Manifold InnerProductSpace ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
  [T2Space M] [LocallyCompactSpace M] {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_growing_seed_compact_correction_same_weighted_dirac
    (C : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A) (B : ActualSpinBorelPartition A)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (dense : (B.actualWeightedDiracRange F smooth C.markedWeight
      C.markedWeight_continuous C.markedWeight_positive).topologicalClosure=⊤)
    (ψ₀ : ∀ x,F.PhysicalFiber x) (S₀ : F.SmoothSection ψ₀)
    (src : MemLp (B.readHilbert F (F.physicalDirac ψ₀)) 2
      (SpinWeightedMeasure A.volume (fun x=>(C.markedWeight x)⁻¹)))
    (ε : ℝ) (ε₀ : 0<ε) :
    ∃ η : ∀ x,F.PhysicalFiber x,F.SmoothSection η ∧ IsCompact (F.sectionSupport η) ∧
      let ψ := F.sectionAdd ψ₀ η
      let ν := SpinWeightedMeasure A.volume (fun x=>(C.markedWeight x)⁻¹)
      let f := B.readHilbert F (F.physicalDirac ψ)
      MemLp f 2 ν ∧ (∫ x,‖f x‖^2 ∂ν)<ε^2 := by
  let ν := SpinWeightedMeasure A.volume (fun x=>(C.markedWeight x)⁻¹)
  let f₀ := B.readHilbert F (F.physicalDirac ψ₀)
  let v := src.toLp f₀
  let W := B.actualWeightedDiracRange F smooth C.markedWeight
    C.markedWeight_continuous C.markedWeight_positive
  have Y : -v∈closure (W : Set (SpinWeightedL2 ActualSpinHilbert A.volume (fun x=>(C.markedWeight x)⁻¹))) := by
    change -v∈W.topologicalClosure
    rw [dense]
    trivial
  obtain ⟨g,hg,hε⟩ := Metric.mem_closure_iff.mp Y ε ε₀
  obtain ⟨η,S,K,Eg⟩ := hg
  refine ⟨η,S,K,?_⟩
  dsimp only
  let ψ := F.sectionAdd ψ₀ η
  let f := B.readHilbert F (F.physicalDirac ψ)
  have gR := B.actualWeightedDiracValue_reads_same_physical_spinor F η S K
    smooth C.markedWeight C.markedWeight_continuous C.markedWeight_positive
  rw [Eg] at gR
  have A : (fun x=>(v+g) x)=ᵐ[ν]f := by
    filter_upwards [Lp.coeFn_add v g,MemLp.coeFn_toLp src,gR] with x h H G
    rw [h]
    change v x+g x=f x
    have H' : v x=f₀ x := H
    rw [H',G]
    unfold f ψ
    rw [F.physicalDirac_sectionAdd (F.smooth_is_C1 S₀) (F.smooth_is_C1 S),B.readHilbert_sectionAdd]
  have L : MemLp f 2 ν := (memLp_congr_ae A).mp (Lp.memLp (v+g))
  have V : L.toLp f=v+g := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp L).trans A.symm
  refine ⟨L,?_⟩
  rw [←actual_Lp_norm_sq_integral L,V]
  rw [dist_eq_norm,show -v-g=-(v+g) by abel,norm_neg] at hε
  exact pow_lt_pow_left₀ hε (norm_nonneg _) (by norm_num : (2:ℕ)≠0)

#print axioms ActualSpinEndHeightCover.actual_growing_seed_compact_correction_same_weighted_dirac
end
end EMClassification.Tod3.SpinEnd