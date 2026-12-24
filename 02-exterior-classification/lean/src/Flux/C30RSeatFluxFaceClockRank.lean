import _native_ldh_flux_15.C30RSeatFluxFaceMovingGram
import _native_ldh_flux_15.C30RSeatFluxMarkedTwoRooms

/-! The physical time primitive need not extend to the edge. On the
tangent space of its own level it drops out, while the physical Killing
column picks up precisely (1+g(T,T))/|U|², including in the squared norm. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 SpinClifford SpinEnd RestHarmonic Recovery ChartCovariance
open scoped Topology ContDiff BigOperators Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel

theorem original_clock_free_finite_face_rank_metric_is_the_true_tangential_pull
    (B:ChartBilinear)(T:E)(d:ℝ)(nz:1+B T T≠0)(sy:∀a b,B a b=B b a)(u v:E):
    let L:=actualNativeFiniteFaceTangentialRank B T 1
    actualNativeFiniteFaceRankMetric B T d 1 u v=d*B (L u) (L v):=by
  intro L
  have r(w:E):L w=w-(1/(1+B T T)*B T w) • T:=by
    simp [L,actualNativeFiniteFaceTangentialRank]
  rw [r u,r v]
  simp only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
  change d*(B u v-(1*(2+1*B T T)/(1+1*B T T)^2)*(B T u*B T v))=_
  rw [sy u T]
  field_simp [nz]
  ring

theorem the_true_section_clock_changes_only_the_Killing_column_of_its_genuine_finite_face_tangent_frame
    (B:ChartBilinear)(T:E)(dt:E→L[ℝ]ℝ)(d:ℝ)(dz:d≠0)(nz:1+B T T≠0)(sy:∀a b,B a b=B b a)
    (unit:dt T=1)(J:V→L[ℝ]E)(flat:∀v:V,dt (J v)=0):
    let q:=1+B T T
    let k:=q/d
    let A:=knActualOriginalSectionRankCLM T (knActualOriginalSectionPrimitiveCLM B T dt d) d
    let L:=actualNativeFiniteFaceTangentialRank B T 1
    let B':=knActualOriginalSectionTransformedMetricCLM B T dt d
    let r:=actualNativeFiniteFaceRankMetric B T d 1
    (∀v:V,A (J v)=L (J v)) ∧ A T=k • L T ∧
      (∀v w:V,B' (J v) (J w)=r (J v) (J w)) ∧
      (∀v:V,B' T (J v)=k*r T (J v)) ∧ B' T T=k^2*r T T:=by
  intro q k A L B' r
  have aw(w:E):A w=w+(d⁻¹*((-(d/q))*B T w+(1-d/q)*dt w)) • T:=rfl
  have lw(w:E):L w=w-(1/q*B T w) • T:=by simp [L,q,actualNativeFiniteFaceTangentialRank]
  have av(v:V):A (J v)=L (J v):=by
    rw [aw,lw,flat,mul_zero,add_zero,sub_eq_add_neg,←neg_smul]
    congr 2
    field_simp [dz] <;> ring
  have lt:L T=q⁻¹ • T:=by
    rw [lw]
    calc
      T-(1/q*B T T) • T=(1-1/q*B T T) • T:=by rw [sub_smul,one_smul]
      _=q⁻¹ • T:=by
        congr 1
        dsimp [q]
        field_simp [nz] <;> ring
  have atime:A T=d⁻¹ • T:=by
    rw [aw,unit,mul_one]
    conv_lhs => lhs; rw [←one_smul ℝ T]
    rw [←add_smul]
    congr 1
    dsimp [q]
    field_simp [dz,nz] <;> ring
  have at':A T=k • L T:=by
    rw [lt,atime,smul_smul]
    congr 1
    exact (show d⁻¹=(q/d)*q⁻¹ by field_simp [dz,show q≠0 from nz])
  have rb(u v:E):r u v=d*B (L u) (L v):=original_clock_free_finite_face_rank_metric_is_the_true_tangential_pull B T d nz sy u v
  have bb(u v:E):B' u v=d*B (A u) (A v):=rfl
  refine ⟨av,at',fun u v=>?_,fun u=>?_,?_⟩
  · rw [bb,rb,av,av]
  · rw [bb,rb,at',av]
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    ring
  · rw [bb,rb,at']
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    ring

#print axioms the_true_section_clock_changes_only_the_Killing_column_of_its_genuine_finite_face_tangent_frame
end
end EMClassification.Tod3.C30RSeatFlux
