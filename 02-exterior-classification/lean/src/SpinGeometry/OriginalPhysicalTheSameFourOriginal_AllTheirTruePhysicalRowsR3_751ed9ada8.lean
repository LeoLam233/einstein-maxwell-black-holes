import C30RSeatSpin.OriginalPhysicalTheSameNativeFiniteWriterKeepsAllFourTrueAlternatingFieldsAndTheSameOriginalErnstValuesR2
import C30RSeatSpin.C30RActualFiniteGaussAndDiracChainsReadTheSameCanonicalOriginalFaceGeometry
import C30RTod6UnequalPositiveUnits

/-! The same two measured linear null units carry the literal Maxwell
and Komar alternating forms, their oriented duals and the three
original Ernst primitives into the physical regular chart. The
differentials in the four original rows are still those of its
actual spacetime writer, even when the signed face is virtual. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Matrix TopologicalSpace
open Tod4 SpinClifford SpinEnd ChartCovariance RestHarmonic StationaryRicci StationaryTransform Recovery
open EMClassification.C30RSeatEnds
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]

private def tod2TheSameBilinearRelabelingCL (C:E→L[ℝ]E):ChartBilinear→L[ℝ]ChartBilinear:=
  ((ContinuousLinearMap.compL ℝ E (E→L[ℝ]ℝ) (E→L[ℝ]ℝ))
      ((ContinuousLinearMap.compL ℝ E E ℝ).flip C)).comp
    ((ContinuousLinearMap.compL ℝ E E (E→L[ℝ]ℝ)).flip C)

theorem c30rTod2_the_original_four_alternating_forms_and_Ernst_primitives_read_their_same_regular_physical_writer_after_its_two_literal_null_units
    (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(N:RestActualOriginalPhysicalEndReceipt H τ)
    (X:E→M)(μ ν:ℝ)(O:Opens E)(a b ψ:E→ℝ)(B:Ix4→Cov2)
    (as:ContDiffOn ℝ ∞ a O)(bs:ContDiffOn ℝ ∞ b O)(ps:ContDiffOn ℝ ∞ ψ O)
    (sm:∀i,ContDiffOn ℝ ∞ (chartB (B i)) O)
    (alt:∀z:E,∀i:Ix4,∀u v:E,chartB (B i) z u v= -chartB (B i) z v u)
    (mixed:∀z∈O,z 0=0→z 1=0→∀n v:E,n 2=0→n 3=0→v 0=0→v 1=0→∀i:Ix4,chartB (B i) z n v=0):
    let C:=c30rTod6PhysicalNullRelabel μ ν
    let F:=X∘C
    let U:=C ⁻¹' (O:Set E)
    let K:=actualExteriorOne (fun q=>H.g q (H.T q))
    let forms:Ix4→MetricField M:=![H.F,actualOrientedDual N.orientation H.g H.F,K,actualOrientedDual N.orientation H.g K]
    let Breg:=fun (i:Ix4)(z:E)=>tod2TheSameBilinearRelabelingCL C (chartB (B i) (C z))
    (∀z∈O,0<z 0→0<z 1→ContMDiffAt STModel STModel ∞ X z ∧ X z∈H.outside ∧
      a z=N.electric (X z) ∧ b z=N.magnetic (X z) ∧ ψ z=N.twist (X z) ∧
      ∀i:Ix4,B i z=restMassActualNativeSpacetimeTensorPull X (forms i) z) →
    IsOpen U ∧ ContDiffOn ℝ ∞ (a∘C) U ∧ ContDiffOn ℝ ∞ (b∘C) U ∧ ContDiffOn ℝ ∞ (ψ∘C) U ∧
    (∀i,ContDiffOn ℝ ∞ (Breg i) U) ∧
    (∀z:E,∀i:Ix4,∀u v:E,Breg i z u v= -Breg i z v u) ∧
    (∀z∈U,0<C z 0→0<C z 1→ContMDiffAt STModel STModel ∞ F z ∧ F z∈H.outside ∧
      a (C z)=N.electric (F z) ∧ b (C z)=N.magnetic (F z) ∧ ψ (C z)=N.twist (F z) ∧
      ∀i:Ix4,∀u v:E,Breg i z u v=forms i (F z) (mfderiv STModel STModel F z u) (mfderiv STModel STModel F z v)) ∧
    ∀z∈U,z 0=0→z 1=0→∀n v:E,n 2=0→n 3=0→v 0=0→v 1=0→∀i:Ix4,Breg i z n v=0:=by
  intro C F U K forms Breg read
  have toO:MapsTo C U O:=fun _ hz=>hz
  have cs:ContDiffOn ℝ ∞ (C:E→E) U:=C.contDiff.contDiffOn
  have slots(i:Ix4)(z u v:E):Breg i z u v=chartB (B i) (C z) (C u) (C v):=rfl
  have fields(i:Ix4):ContDiffOn ℝ ∞ (Breg i) U:=by
    let P:Cov2:=fun z a b=>chartB (B i) (C z) (C (eAxis a)) (C (eAxis b))
    have same:chartB P=Breg i:=by
      funext z
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      change chartB P z u v=Breg i z u v
      calc
        _=chartB P z (∑ a:Ix4,u a • eAxis a) (∑ b:Ix4,v b • eAxis b):=by
          rw [sum_smul_eAxis,sum_smul_eAxis]
        _=Breg i z (∑ a:Ix4,u a • eAxis a) (∑ b:Ix4,v b • eAxis b):=by
          simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
            smul_eq_mul,chartB_axes,slots,P]
        _=_:=by rw [sum_smul_eAxis,sum_smul_eAxis]
    rw [←same]
    apply actual_chartMetricCLM_smooth
    intro a b
    have f:ContDiffOn ℝ ∞ (fun z:E=>chartB (B i) (C z)) U:=(sm i).comp cs toO
    exact (f.clm_apply (contDiffOn_const (c:=C (eAxis a)))).clm_apply (contDiffOn_const (c:=C (eAxis b)))
  refine ⟨O.isOpen.preimage C.continuous,as.comp cs toO,bs.comp cs toO,ps.comp cs toO,fields,?_,?_,?_⟩
  · intro z i u v
    rw [slots,slots]
    exact alt (C z) i (C u) (C v)
  · intro z hz z0 z1
    obtain ⟨xs,out,ear,br,pr,real⟩:=read (C z) hz z0 z1
    have md:ContMDiffAt STModel STModel ∞ (C:E→E) z:=contMDiffAt_iff_contDiffAt.mpr C.contDiff.contDiffAt
    have df(v:E):mfderiv STModel STModel F z v=mfderiv STModel STModel X (C z) (C v):=by
      have e:=mfderiv_comp_apply (I:=STModel) (I':=STModel) (I'':=STModel)
        z (xs.mdifferentiableAt (by simp)) (md.mdifferentiableAt (by simp)) v
      rw [mfderiv_eq_fderiv,C.fderiv] at e
      exact e
    refine ⟨xs.comp z md,out,ear,br,pr,?_⟩
    intro i u v
    rw [slots,df,df]
    have eq:=congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m) (real i)
    rw [show chartB (B i) (C z) (C u) (C v)=
      chartB (restMassActualNativeSpacetimeTensorPull X (forms i)) (C z) (C u) (C v) by
        simp only [chartB_eval,eq]]
    exact actual_recovery_original_native_tensor_pull_reads_all_physical_tangent_pairings
      (forms i) X (C z) (C u) (C v)
  · intro z hz h0 h1 n v n2 n3 v0 v1 i
    have fixz:C z=z:=c30rTod6_true_positive_units_fix_angular_zero μ ν z h0 h1
    have fixv:C v=v:=c30rTod6_true_positive_units_fix_angular_zero μ ν v v0 v1
    have cn2:C n 2=0:=by simp [C,c30rTod6PhysicalNullRelabel,ContinuousLinearMap.smulRight_apply,eAxis,axisRead,n2]
    have cn3:C n 3=0:=by simp [C,c30rTod6PhysicalNullRelabel,ContinuousLinearMap.smulRight_apply,eAxis,axisRead,n3]
    have hO:z∈O:=by have a:C z∈O:=hz; rwa [fixz] at a
    rw [slots,fixz,fixv]
    exact mixed z hO h0 h1 (C n) v cn2 cn3 v0 v1 i

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_original_four_alternating_forms_and_Ernst_primitives_read_their_same_regular_physical_writer_after_its_two_literal_null_units