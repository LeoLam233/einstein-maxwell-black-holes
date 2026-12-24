import C30RTod5TheChosenPhysicalAFSwitchOwnsOneExactInstalledCartesianTensorAndTheSameSmoothHarmonicCoordinateOnItsEntireReceivingRoom
import C30RTod5EveryActualHarmonicPointOfTheSameLateDoubleIsInItsCorrectCartesianRawSwitchOrStaticRegionWithTheLiteralPhysicalWeight
import C30RTod5GenuineNativeTemporalCutoffHasBothExactPhysicalEndsR3

namespace EMClassification.Tod4
open Set Filter Function Matrix Topology
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- The single Cartesian written tensor can be used across the raw
end, the actual transition and the short unrounded flat buffer. It
has the exact endpoint values on their entire physical ranges. -/
theorem c30rTod5_the_late_cartesian_ADM_interpolation_has_both_exact_matrices_on_the_literally_unrounded_far_end
    (G H:Matrix Ix4 Ix4 ℝ)(r ε:ℝ)(ep:0<ε)
    (Gu:IsUnit G.det)(Hu:IsUnit H.det)(GS:G.transpose=G)(HS:H.transpose=H)
    (GT:(G⁻¹) 0 0<0)(HT:(H⁻¹) 0 0<0)
    (J K:SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (Jg:∀a b,actualFillingPair4 G a b=graphMinkowskiPair (J a) (J b))
    (Kh:∀a b,actualFillingPair4 H a b=graphMinkowskiPair (K a) (K b)):
    let χ:=Real.smoothTransition ((r-ε)/ε)
    let F:=c30rTod5GenuineNativeTemporalCutoff G H χ
    (r≤ε→F=G) ∧ (2*ε≤r→F=H) ∧ F.det<0 ∧ F.transpose=F:=by
  intro χ F
  have χI:χ∈Icc (0:ℝ) 1:=⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  obtain ⟨a,b,c,d,_,_⟩:=
    c30rTod5_native_physical_annular_switch_has_the_exact_two_endpoints_its_own_lorentz_frame_and_temporal_covector
      G H χ χI Gu Hu GS HS GT HT J K Jg Kh
  refine ⟨fun h=>a (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ep.le)),?_,c,d⟩
  intro h
  apply b
  apply Real.smoothTransition.one_of_one_le
  exact (le_div_iff₀ ep).mpr (by linarith)

variable {M U T I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U][ChartedSpace SpaceModel U][IsManifold STModel ∞ M][IsManifold CutModel ∞ U][Fintype I]
  {H:ClassificationInput (M:=M) (S:=U)}{τ:ℝ}
variable {K:Set (C30RBase H)}{d:K→ℝ}{A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T (ℝ×ℝ)}
  {L:(ℝ×(ℝ×ℝ))≃L[ℝ]SpaceModel}{R:C30RTod5ActualSameTruncationShellRoster A L I}{S:Set ℝ}

/-- The weight of the actually installed transition is the same
one computed from its original harmonic Cartesian norm, even at
the two endpoints of the closed transition annulus. -/
theorem c30rTod5_the_overlap_weight_read_by_the_true_filling_is_the_real_cartesian_radius_cutoff_at_each_original_switch_point
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q A L R S)
    (old:Bool×C30RBase H)(terminal j:T)(u:Bool×C30RBase H)(x:ActualFillingDouble d)
    (xs:x∈R.physicalRoom (.switch j u))(si:x.val.2∈R.side (R.label j))
    (ε r:ℝ)(cut:c30rTod5ActualRadialFillCutoff (R.lo (R.label j)) (R.hi (R.label j)) (d x.val.2)=
      Real.smoothTransition ((r-ε)/ε)):
    let F:=(W.physicalRoomBook old terminal).physicalFilling
    let y:=(A.closedWrittenDoubleCover.repackNative L).chart (.inr j) x
    F.cut (.switch j u) y=Real.smoothTransition ((r-ε)/ε):=by
  intro F y
  let WR:=W.physicalRoomBook old terminal
  let C:=A.closedWrittenDoubleCover.repackNative L
  have p:x∈(C.chart (.inr j)).source:=WR.atHome (.switch j u) xs
  change WR.trueCutoff ((C.chart (.inr j)).symm (C.chart (.inr j) x))=_
  rw [(C.chart (.inr j)).left_inv p,WR.trueCutoff_reads_same_label x (R.label j) si]
  exact cut

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_late_cartesian_ADM_interpolation_has_both_exact_matrices_on_the_literally_unrounded_far_end
#print axioms EMClassification.Tod4.c30rTod5_the_overlap_weight_read_by_the_true_filling_is_the_real_cartesian_radius_cutoff_at_each_original_switch_point
