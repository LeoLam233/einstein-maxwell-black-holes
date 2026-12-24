import integration_tod3.PairedFluxActualGlobalDoubleLocalBook
import integration_tod3.PairedFluxActualOneChartSwitchStokes

/-! The local two-sided Stokes book uses the same chart density.
Its actual half-chart divergence reads are automatically integrable;
the seam receipt only specifies the true a.e. read and normal flux. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinClifford RestHarmonic
open scoped Topology ContDiff BigOperators NNReal ENNReal Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 13500000

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M] {A : ActualSpatialMetricAtlas M}

def ActualNativeSwitchedCollar.physicalBorelReader (C : ActualNativeSwitchedCollar A) : M→ℝ :=
  C.chartIntegrand ∘ nullAreaChartExtension (A.chart C.p).symm (0:SpaceModel)

omit [BorelSpace M] [Nonempty M] [SecondCountableTopology M] in
theorem ActualNativeSwitchedCollar.physicalBorelReader_true
    (C : ActualNativeSwitchedCollar A) {x : M} (hx : x∈C.U) :
    C.physicalBorelReader x=C.chartIntegrand (A.chart C.p x) := by
  unfold ActualNativeSwitchedCollar.physicalBorelReader
  rw [Function.comp_apply,actual_native_forwardChartExtension_reads_source _ (C.sub hx)]

theorem ActualNativeSwitchedCollar.physicalBorelReader_integrable
    (C : ActualNativeSwitchedCollar A) :
    Measurable C.physicalBorelReader ∧ IntegrableOn C.physicalBorelReader C.U A.volume := by
  let p := C.p
  let e := A.chart p
  let r := C.chartIntegrand
  let g := nullAreaChartExtension e.symm (0:SpaceModel)
  let F := actual_native_tested_switch_density (A.metric p) C.first C.second C.cutoff C.E C.J
  let ρ := actualHorizontalChartDensity (A.metric p)
  let dens := fun y=>ENNReal.ofReal (ρ y)
  have fr : r=actual_native_switch_cutoff_read (A.metric p) C.first C.second C.cutoff C.E C.J := rfl
  obtain ⟨rM,FI⟩ := actual_native_switch_cutoff_local_measurable_integrable e.target e.open_target
    (A.metric p) (A.metricSmooth p) C.sym C.pos C.first C.second C.cutoff C.E C.J
    C.dFirst C.dSecond C.dCutoff C.cCutoff C.subCutoff C.dE C.dJ
  rw [←fr] at rM
  have gM : Measurable g := nullAreaChartExtension_measurable e.symm _
  have hT : MeasurableSet e.target := e.open_target.measurableSet
  let μ := (volume : Measure SpaceModel).restrict e.target
  have denM : AEMeasurable dens μ := ((A.chartDensity_continuousOn p).aemeasurable hT).ennreal_ofReal
  have dfin : ∀ᵐ x ∂μ,dens x<⊤ := ae_of_all _ fun _=>ENNReal.ofReal_lt_top
  have RI : Integrable r ((A.writtenVolume p).restrict e.target) := by
    change Integrable r (((volume : Measure SpaceModel).withDensity dens).restrict e.target)
    rw [restrict_withDensity hT]
    apply (integrable_withDensity_iff_integrable_smul₀' denM dfin).mpr
    have EQ (y : SpaceModel) : (dens y).toReal • r y=F y := by
      unfold dens
      rw [ENNReal.toReal_ofReal (show 0≤ρ y from Real.sqrt_nonneg _),smul_eq_mul]
      rfl
    exact (FI.mono_measure Measure.restrict_le_self).congr (ae_of_all _ (fun y=>(EQ y).symm))
  have Y := A.physicalWindow_forward_measurePreserving p hT (Subset.refl _)
  rw [show A.physicalImage p e.target=e.source from e.symm.image_source_eq_target] at Y
  have rp : Integrable (r ∘ g) (A.volume.restrict e.source) := Y.integrable_comp_of_integrable RI
  exact ⟨rM.comp gM,rp.mono_measure (Measure.restrict_mono C.sub le_rfl)⟩

theorem ActualNativeSwitchedCollar.actual_double_same_two_readers_tile
    (p : M) (L R : ActualNativeSwitchedCollar A) (s : ℝ) (w : M→ℝ)
    (inside : L.U∩R.U⊆(A.chart p).source)
    (seam : (A.chart p) '' (L.U∩R.U)⊆actualSpaceCubeEquiv ⁻¹' (univ×ˢ ({s}:Set ℝ)))
    (lread : w=ᵐ[A.volume.restrict L.U] L.physicalBorelReader)
    (rread : w=ᵐ[A.volume.restrict R.U] R.physicalBorelReader)
    (outerL : L.face L.near=0) (outerR : R.face R.far=0)
    (wallL : ∀ q,actualNativeSpinCollarFace (A.metric L.p) L.field L.far q=0)
    (wallR : ∀ q,actualNativeSpinCollarFace (A.metric R.p) R.field R.near q=0) :
    ∃ C : ActualClosedPhysicalSwitchTile A w,C.U=L.U∪R.U ∧ IntegrableOn w C.U A.volume := by
  obtain ⟨lm,lI⟩ := L.physicalBorelReader_integrable
  obtain ⟨rm,rI⟩ := R.physicalBorelReader_integrable
  let C : ActualClosedPhysicalSwitchTile A w :=
    { U := L.U∪R.U, measurable := L.meas.union R.meas
      localShape := Or.inr ⟨p,L,R,s,L.physicalBorelReader,R.physicalBorelReader,rfl,
        lm,rm,inside,seam,fun _ hx=>L.physicalBorelReader_true hx,fun _ hx=>R.physicalBorelReader_true hx,
        lread,rread,outerL,outerR,wallL,wallR⟩ }
  exact ⟨C,rfl,integrableOn_union.mpr ⟨lI.congr lread.symm,rI.congr rread.symm⟩⟩

#print axioms ActualNativeSwitchedCollar.physicalBorelReader_true
#print axioms ActualNativeSwitchedCollar.physicalBorelReader_integrable
#print axioms ActualNativeSwitchedCollar.actual_double_same_two_readers_tile
end
end EMClassification.Tod3.SwitchedFlux
