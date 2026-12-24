import integration_tod3.SpinActualOneSidedTrueCompactSequence
import integration_tod3.RecoveryActualEqualityScalarFromSameDefects
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux Matrix
open EMClassification.PairedFlux
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000

theorem kn_actual_the_real_metric_dual_of_its_native_electric_vector_is_the_genuine_coordinate_covector_of_any_scalar_whose_true_frame_derivative_is_its_multiple
    (h:SpatialCov2) (φ:SpaceModel→ℝ) (x:SpaceModel) (k:ℝ) (e:Tangent) (V:SpaceModel)
    (s:∀i j,h x i j=h x j i) (pos:∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h x) v)
    (vec:V.ofLp=(actualSpinFrame (h x)).mulVec e) (row:actualNativeFrameD h φ x=k • e):
    normCutSpatialPartial φ x=k • (h x).mulVec V.ofLp:=by
  let J:=actualSpinFrame (h x)
  let a:=normCutSpatialPartial φ x
  have iden:h x*(J*J.transpose)=1:=(actual_spin_dual_frame_reads_metric (h x) s pos).1
  have d:J.transpose.mulVec a=k • e:=row
  calc
    a=(h x*(J*J.transpose)).mulVec a:=by rw [iden,Matrix.one_mulVec]
    _=(h x).mulVec (J.mulVec (J.transpose.mulVec a)):=by simp only [Matrix.mulVec_mulVec]
    _=k • (h x).mulVec V.ofLp:=by rw [d,Matrix.mulVec_smul,Matrix.mulVec_smul,vec]

theorem kn_actual_the_same_physical_unreflected_Dirac_geometry_after_zero_spin_price_makes_its_own_electric_current_divergence_free_and_reads_both_Killing_scalar_derivatives_in_its_original_metric
    {Y:Type*} [TopologicalSpace Y] {A:ActualSpatialMetricAtlas Y}
    {t R:Y→ℝ} {E Z:RestActualSpatialDivergenceField A} (G:ActualUnreflectedPhysicalPairedGeometry t R E Z)
    (K:Y→M3) (sq:∀x,matrixSq (K x)=(G.S x).K₂)
    (p N:Y→ℝ) (registered:∀x,(G.S x).p=p x ∧ (G.S x).n=N x)
    (pd:∀x,actualNativeFrameD (A.metric x) (p ∘ (A.chart x).symm) (A.chart x x)=
      (G.S x).n • G.fE x-cross3 (G.X x) (G.S x).magnetic)
    (nd:∀x,actualNativeFrameD (A.metric x) (N ∘ (A.chart x).symm) (A.chart x x)=
      (G.S x).p • G.fE x-matrixAt (K x) (G.X x)-G.b x • (G.S x).magnetic-
        pRaw (G.S x).a (G.S x).j (G.S x).E₁ (G.S x).B₁-((G.S x).n/2) • cross3 (G.X x) (G.S x).c)
    (s:∀x i j,A.metric x (A.chart x x) i j=A.metric x (A.chart x x) j i)
    (pos:∀x (v:Tangent),v≠0→0<spinPhysicalQuadratic (A.metric x (A.chart x x)) v)
    (zero:∀x,(G.S x).K₂=0 ∧ (G.S x).E₁=0 ∧ (G.S x).B₁=0 ∧ (G.S x).c=0 ∧ (G.S x).magnetic=0):
    ∀x,let h:=A.metric x (A.chart x x)
      let V:=(E.vector x (A.chart x x)).ofLp
      K x=0 ∧ E.divergence x=0 ∧ -1<p x ∧
        normCutSpatialPartial (p ∘ (A.chart x).symm) (A.chart x x)=N x • h.mulVec V ∧
        normCutSpatialPartial (N ∘ (A.chart x).symm) (A.chart x x)=p x • h.mulVec V:=by
  intro x h V
  obtain ⟨k,dP,dN,_,dE⟩:=actual_zero_spin_defect_reduces_same_physical_differential_rows
    (G.S x) (K x) (G.X x) (G.fE x) _ _ (G.db x) (G.b x) (G.divE x) (sq x) (zero x)
    (pd x) (G.dbExact x) (nd x) (G.divExact x)
  have c:(G.S x).c=0:=(zero x).2.2.2.1
  have E0:E.divergence x=0:=by
    rw [G.electricStarDiv,dE,c,G.divCurvatureZero]
    simp [dot3]
  have v:V=(actualSpinFrame h).mulVec (G.fE x):=by
    have z:=G.electric x
    simpa only [EStar,c,smul_zero,sub_zero] using z
  have den:1<(G.S x).p+2:=(G.S x).denominator
  have lo:-1<p x:=by rw [←(registered x).1];linarith only [den]
  have dp:=kn_actual_the_real_metric_dual_of_its_native_electric_vector_is_the_genuine_coordinate_covector_of_any_scalar_whose_true_frame_derivative_is_its_multiple
    (A.metric x) _ (A.chart x x) _ (G.fE x) (E.vector x (A.chart x x)) (s x) (pos x) v dP
  have dn:=kn_actual_the_real_metric_dual_of_its_native_electric_vector_is_the_genuine_coordinate_covector_of_any_scalar_whose_true_frame_derivative_is_its_multiple
    (A.metric x) _ (A.chart x x) _ (G.fE x) (E.vector x (A.chart x x)) (s x) (pos x) v dN
  exact ⟨k,E0,lo,(registered x).2 ▸ dp,(registered x).1 ▸ dn⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_real_metric_dual_of_its_native_electric_vector_is_the_genuine_coordinate_covector_of_any_scalar_whose_true_frame_derivative_is_its_multiple
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_same_physical_unreflected_Dirac_geometry_after_zero_spin_price_makes_its_own_electric_current_divergence_free_and_reads_both_Killing_scalar_derivatives_in_its_original_metric
