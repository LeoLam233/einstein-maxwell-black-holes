import integration_tod3.SpinActualTheSameOriginalHorizontalGaussBookAndKillingDerivativesGenerateTheNativeThresholdFirstJet
import TOD2_FORWARD_KN_ACTUAL_REAL_GAUSS_LAPSE_AND_POTENTIAL_SMOOTH_AT_THEIR_OWN_CENTERS_IN_THE_ORIGINAL_PHYSICAL_ATLAS_ARE_SMOOTH_ON_EVERY_WHOLE_NAT_HC347E8E56C_M113

/-! The canonical first-geometry record is produced on the same native
Gauss book and with the same K, using only the two actual measured
Killing rows at each of their own marked points. The honest two-way
coordinate changes extend the scalar regularity to every chart;
neither field nor the old Hodge hand is selected a second time. -/
namespace EMClassification.Tod3.Recovery
open Set Function Tod4 SpinClifford RestHarmonic PairedGeometry SpinEnd
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false

def actual_Gauss_the_same_original_measured_book_with_its_two_marked_scalar_jets_constructs_its_own_global_first_geometry
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace SpaceModel Q]
    (C : ActualSpatialMetricAtlas Q)
    (fw : ∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source)
    (bw : ∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target)
    {t R : Q→ℝ} {E Z : RestActualSpatialDivergenceField C}
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z)
    (K : Q→M3) (ks : ∀q i j,K q i j=K q j i)
    (kt : ∀q,∑ i : Ix3,K q i i=0) (ksq : ∀q,matrixSq (K q)=(G.S q).K₂)
    (p N : Q→ℝ) (same : ∀q,(G.S q).p=p q ∧ (G.S q).n=N q)
    (rows : ∀q,let a:=C.chart q; let h:=C.metric q; let y:=a q; let S:=G.S q
      ContDiffAt ℝ ∞ (p∘a.symm) y ∧ ContDiffAt ℝ ∞ (N∘a.symm) y ∧
      actualNativeFrameD h (p∘a.symm) y=S.n • G.fE q-cross3 (G.X q) S.magnetic ∧
      actualNativeFrameD h (N∘a.symm) y=S.p • G.fE q-matrixAt (K q) (G.X q)-G.b q • S.magnetic-
        pRaw S.a S.j S.E₁ S.B₁-(S.n/2) • cross3 (G.X q) S.c) :
    {J : ActualHorizontalPairedFirstGeometry G // J.K=K} := by
  have pe : (fun q=>(G.S q).p)=p := funext (fun q=>(same q).1)
  have ne : (fun q=>(G.S q).n)=N := funext (fun q=>(same q).2)
  refine ⟨{
    K := K
    Ksym := ks
    Ktrace := kt
    Ksq := ksq
    pSmooth := ?_
    nSmooth := ?_
    potential := ?_
    lapse := ?_
  },rfl⟩
  · rw [pe]
    exact kn_actual_true_marked_gauss_scalars_smooth_in_each_own_chart_center_are_generically_smooth_on_the_whole_of_every_physical_chart_target_using_actual_two_way_smooth_overlap_coordinates
      C fw bw p (fun q=>(rows q).1)
  · rw [ne]
    exact kn_actual_true_marked_gauss_scalars_smooth_in_each_own_chart_center_are_generically_smooth_on_the_whole_of_every_physical_chart_target_using_actual_two_way_smooth_overlap_coordinates
      C fw bw N (fun q=>(rows q).2.1)
  · intro q
    rw [pe]
    exact (rows q).2.2.1
  · intro q
    rw [ne]
    exact (rows q).2.2.2

#print axioms actual_Gauss_the_same_original_measured_book_with_its_two_marked_scalar_jets_constructs_its_own_global_first_geometry
end
end EMClassification.Tod3.Recovery
