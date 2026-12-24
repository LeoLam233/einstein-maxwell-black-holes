import C30RSeatEndsAnySingleFixedGenuineWhollyAttainedMaterialTubeWithItsTwoTrueNullLegsAndOriginalReturnPaysItsActualFiniteRindlerAtlasWithoutChoosingADifferentClockOrAngularSourceR2
open Set Filter Function Topology MeasureTheory TopologicalSpace
open scoped Topology Manifold ContDiff Interval
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance
noncomputable section
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

theorem the_normalized_full_counting_wedge_with_its_actual_continuous_phase_and_the_same_whole_clock_owns_the_true_finite_all_order_rindler_atlas
 {C K:Type*}[TopologicalSpace C][TopologicalSpace K][ChartedSpace (ℝ×ℝ) K][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ K][CompactSpace K]
 (H:ClassificationInput (M:=M) (S:=S))(toK:C→K)(onto:Surjective toK)(P:StationaryFlow C)
 (κ T η:ℝ)(kp:0<κ)(tp:0<T)(ep:0<η)(period:∀y,P.eval T y=y)
 (G:ℝ→ℝ→C→M)(Y:(ℝ×ℝ)×K→M)(q:K→M)(k n:K→SpaceTimeModel)
 (positive:∀u v:ℝ,0<u→0<v→Real.sqrt (u*v)<η→∀y:C,G u v y∈H.outside)
 (move:∀ s y u v,G u v y∈H.outside→
        H.flow.eval s (G u v y)=G (Real.exp (κ*s)*u) (Real.exp (-(κ*s))*v) (P.eval s y))
 (eqY:∀u v y,Y ((u,v),toK y)=G u v y)
    (signed:∀ m:K,let I₂:=𝓘(ℝ,ℝ×ℝ)
      (∀ᶠ z:(ℝ×ℝ)×K in 𝓝 (0,m),∃E:OpenPartialHomeomorph ((ℝ×ℝ)×K) M,
        z∈E.source ∧ Y=ᶠ[𝓝 z]E ∧ ContMDiffAt (I₂.prod I₂) STModel ∞ Y z ∧
        ContMDiffAt STModel (I₂.prod I₂) ∞ E.symm (Y z)) ∧
      Y (0,m)=q m ∧
      (∀u v:ℝ×ℝ,(show SpaceTimeModel from mfderiv (I₂.prod I₂) STModel Y (0,m) (u,v))=
        u.1 • k m+u.2 • n m+(show SpaceTimeModel from mfderiv I₂ STModel q m v)) ∧
      H.g (q m) (k m) (k m)=0 ∧ H.g (q m) (n m) (n m)=0 ∧ H.g (q m) (k m) (n m)=1/2 ∧
      FutureCausal H.g H.timeDirection (q m) (k m) ∧ FutureCausal H.g H.timeDirection (q m) (-(n m)) ∧
      ∀v:ℝ×ℝ,let u:SpaceTimeModel:=mfderiv I₂ STModel q m v
        H.g (q m) (k m) u=0 ∧ H.g (q m) (n m) u=0 ∧ (v≠0→0<H.g (q m) u u)):
 let a:=Real.exp (κ*T)
 (1<a ∧ (∀p∈truePositiveNormalSquare η,∀y,Y (p,y)∈H.outside) ∧
   (∀p∈truePositiveNormalSquare η,(a*p.1,p.2/a)∈truePositiveNormalSquare η→∀y,H.flow.eval T (Y (p,y))=Y ((a*p.1,p.2/a),y)) ∧
   OriginalFiniteTrueAllTimeRindlerAtlas H Y κ):=by
 classical
 intro a
 have ag:1<a:=Real.one_lt_exp_iff.mpr (mul_pos kp tp)
 have inside(p:ℝ×ℝ)(hp:p∈truePositiveNormalSquare η)(y:K):Y (p,y)∈H.outside:=by
  obtain ⟨z,rfl⟩:=onto y
  have small:Real.sqrt (p.1*p.2)<η:=(Real.sqrt_lt' ep).2 (by rw [pow_two];exact mul_lt_mul'' hp.1.2 hp.2.2 hp.1.1.le hp.2.1.le)
  change Y ((p.1,p.2),toK z)∈H.outside
  rw [eqY]
  exact positive _ _ hp.1.1 hp.2.1 small z
 have ret(p:ℝ×ℝ)(hp:p∈truePositiveNormalSquare η)(_ha:(a*p.1,p.2/a)∈truePositiveNormalSquare η)(y:K):
    H.flow.eval T (Y (p,y))=Y ((a*p.1,p.2/a),y):=by
  obtain ⟨z,rfl⟩:=onto y
  have yz:Y (p,toK z)=G p.1 p.2 z:=eqY p.1 p.2 z
  have v:=move T z p.1 p.2 (yz ▸ inside p hp (toK z))
  have fact:Real.exp (-(κ*T))*p.2=p.2/a:=by rw [Real.exp_neg];change a⁻¹*p.2=_;rw [div_eq_mul_inv,mul_comm]
  rw [period,fact] at v
  rw [yz,eqY]
  exact v
 refine ⟨ag,inside,ret,a_fixed_genuine_normal_writer_with_its_own_two_null_legs_and_periodic_boost_pays_the_whole_actual_rindler_atlas_on_its_unchanged_compact_angle H Y κ T a η ag ep q k n ?_ inside ret⟩
 intro y
 obtain ⟨rm,center,jet,kk,nn,kn,_,_,ort⟩:=signed y
 exact ⟨rm,center,jet,kk,nn,kn,fun v=>⟨(ort v).1,(ort v).2.1⟩⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_normalized_full_counting_wedge_with_its_actual_continuous_phase_and_the_same_whole_clock_owns_the_true_finite_all_order_rindler_atlas
