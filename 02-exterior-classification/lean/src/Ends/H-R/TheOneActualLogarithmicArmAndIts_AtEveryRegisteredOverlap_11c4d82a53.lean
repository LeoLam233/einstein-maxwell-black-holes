import C30RSeatEndsTheGenuineStationaryReturnOnTheOpenExteriorQuadrantFixesBothTruePhysicalNormalEigenlinesOfItsSignedExtensionAtTheAttainedOriginR2
import C30RSeatEndsTwoOriginalPairedNullFramesWithTheSamePhysicalHyperbolicReturnHaveTheReciprocalScalesReadByTheirActualLorentzPairingAtThatMarkR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M]
local notation "X" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Z" => (ℝ×(ℝ×Ω))

/-- The original R20 arm supplies an open physical return and the written
positive quadrant of one metric. The same given signed writer then supplies
its own two normalized material normal columns; the transition to any original
pair with the oriented return is measured by the actual Lorentz pairing. -/
theorem the_same_original_registered_signed_writer_of_a_physical_logarithmic_arm_has_both_reciprocal_normal_scales_without_an_extra_return_or_metric_row_on_the_origin
    (H:ClassificationInput (M:=M) (S:=S)){C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
    (J:ℝ→ℝ×C→M)(κ s a:ℝ)(gain:1<a)(y:C)(m:M)(j:Z→M)
    (own:ActualPhysicalOverlapWrittenBy J κ y m j)
    (O:Set X)(op:IsOpen O)(G F:Cov2)
    (centre:(chartAt Ω y y).1 • eAxis 2+(chartAt Ω y y).2 • eAxis 3∈O)
    (sm:∀i l,ContDiffOn ℝ ∞ (fun z=>G z i l) O ∧ ContDiffOn ℝ ∞ (fun z=>F z i l) O)
    (row:∀z∈O,G z 0 1=1/2)
    (exterior:let c:=chartAt Ω y
         let I:=fun z:X=>J (κ*z 0*z 1/2) (Real.log (z 0)/κ,c.symm (z 2,z 3))
         ∀z∈O,0<z 0→0<z 1→G z=restMassActualNativeSpacetimeTensorPull I H.g z ∧
         F z=restMassActualNativeSpacetimeTensorPull I H.F z ∧
         I (gncActualFourQuadrantBoost a z)=H.flow.eval s (I z)):
    let c:=chartAt Ω y;let b:=c y;let p:=b.1 • eAxis 2+b.2 • eAxis 3
    let η:=fun z:X=>(z 1,z 0,z 2,z 3);let i:=j∘η
    let D:=mfderiv NativeSpaceTimeModel STModel i p
    i p=m ∧ H.flow.eval s m=m ∧
      H.framePush s m (D (eAxis 0))=a • D (eAxis 0) ∧
      H.framePush s m (D (eAxis 1))=a⁻¹ • D (eAxis 1) ∧
      H.g m (D (eAxis 0)) (D (eAxis 1))=1/2 ∧
      ∀k l:TVec m,H.g m k l=1/2→H.framePush s m k=a • k→H.framePush s m l=a⁻¹ • l→
        let r:=2*H.g m (D (eAxis 0)) l
        r≠0 ∧ D (eAxis 0)=r • k ∧ D (eAxis 1)=r⁻¹ • l ∧
          (∀w:TVec m,H.g m k w≠0→(0<r ↔ 0<(H.g m (D (eAxis 0)) w)*(H.g m k w))) ∧
          ∀A B:ℝ,H.actualExpBase (m,A • D (eAxis 0)+B • D (eAxis 1))=
            H.actualExpBase (m,(A*r) • k+(B*r⁻¹) • l):=by
  classical
  intro c b p η i D
  let I:=fun z:X=>J (κ*z 0*z 1/2) (Real.log (z 0)/κ,c.symm (z 2,z 3))
  have mat:∀z∈O,0<z 0→0<z 1→G z=restMassActualNativeSpacetimeTensorPull I H.g z ∧ F z=restMassActualNativeSpacetimeTensorPull I H.F z:=
    fun z hz h₁ h₂=>⟨(exterior z hz h₁ h₂).1,(exterior z hz h₁ h₂).2.1⟩
  obtain ⟨at0,_,V,vo,vp,_,smooth,matchJ,jets⟩:=
    each_actual_signed_origin_chart_of_the_true_mixed_R20_arm_recovers_every_closed_quadrant_jet_of_both_fields_from_the_original_smooth_metric_and_Faraday_tensor H J κ y m j own O op G F centre sm mat
  have ip:i p=m:=at0
  have p0:p 0=0:=by simp [p,eAxis]
  have p1:p 1=0:=by simp [p,eAxis]
  let B:=gncActualFourQuadrantBoost a
  have fix:B p=p:=gnc_actual_four_quadrant_boost_fixes_whole_label_axis a p p0 p1
  have stay:Tendsto B (𝓝 p) (𝓝 p):=by
    have h:ContinuousAt B p:=(gnc_actual_four_quadrant_boost_has_true_fderiv a p).continuousAt
    simpa only [fix] using h.tendsto
  have germ:∀ᶠ z in 𝓝 p,0<z 0→0<z 1→i (B z)=H.flow.eval s (i z):=by
    filter_upwards [op.mem_nhds centre,vo.mem_nhds vp,stay.eventually (vo.mem_nhds vp)] with z oz vz bz
    intro za zb
    have first:0<(B z) 0:=by
      have v:= (gnc_actual_four_quadrant_boost_reads_all_coordinates a z).1
      change (B z) 0=a*(z 0) at v
      exact v.symm ▸ mul_pos (lt_trans zero_lt_one gain) za
    calc
      i (B z)=I (B z):=matchJ _ bz first
      _=H.flow.eval s (I z):=(exterior _ oz za zb).2.2
      _=H.flow.eval s (i z):=congrArg (H.flow.eval s) (matchJ z vz za).symm
  obtain ⟨fp,eu,ev,_,_⟩:=a_true_stationary_return_on_the_open_quadrant_gives_both_normal_columns_and_the_entire_fixed_angular_block_of_the_same_attained_signed_chart H s a i p p0 p1 ((smooth.contMDiffAt (vo.mem_nhds vp)).mdifferentiableAt (by decide)) germ
  have half:H.g (i p) (D (eAxis 0)) (D (eAxis 1))=1/2:=by
    have h: G p 0 1=restMassActualNativeSpacetimeTensorPull i H.g p 0 1:=(jets p vp (le_of_eq p0.symm) (le_of_eq p1.symm) [] 0 1).1
    exact h.symm.trans (row p centre)
  change H.framePush s (i p) (D (eAxis 0))=a • D (eAxis 0) at eu
  change H.framePush s (i p) (D (eAxis 1))=a⁻¹ • D (eAxis 1) at ev
  have hp:H.flow.eval s m=m:=by simpa only [ip] using fp
  have hu:H.framePush s m (D (eAxis 0))=a • D (eAxis 0):=by rw [←ip];exact eu
  have hv:H.framePush s m (D (eAxis 1))=a⁻¹ • D (eAxis 1):=by rw [←ip];exact ev
  have hrow:H.g m (D (eAxis 0)) (D (eAxis 1))=1/2:=by rw [←ip];exact half
  refine ⟨ip,hp,hu,hv,hrow,?_⟩
  intro k l hkl ek el r
  obtain ⟨ne,uk,vl,test⟩:=two_normal_pairs_of_the_same_actual_fixed_stationary_spacetime_mark_with_the_same_reciprocal_hyperbolic_eigenvalues_are_related_by_the_single_ratio_read_by_the_original_metric H m s a hp gain k l (D (eAxis 0)) (D (eAxis 1)) hkl hrow ek el hu hv
  refine ⟨ne,uk,vl,test,?_⟩
  intro A B
  exact congrArg (fun v:SpaceTimeModel=>H.actualExpBase (m,v)) (congrArg₂ (·+·) ((congrArg (A • ·) uk).trans (smul_smul A r k)) ((congrArg (B • ·) vl).trans (smul_smul B r⁻¹ l)))
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_original_registered_signed_writer_of_a_physical_logarithmic_arm_has_both_reciprocal_normal_scales_without_an_extra_return_or_metric_row_on_the_origin
