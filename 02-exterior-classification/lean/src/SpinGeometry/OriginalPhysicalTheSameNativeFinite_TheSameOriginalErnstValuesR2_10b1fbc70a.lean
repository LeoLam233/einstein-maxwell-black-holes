import C30RSeatSpin.OriginalPhysicalTheSameThreeCountedPositiveCapsKeepTheirOwnFullSignedPhysicalWritersAndActualNativeAngularReaders
import C30RSeatEndsTheSameActualStationaryFaradayFieldHasAnAlternatingSignedTwoNormalExtensionEverywhereWithReversedNormalLegsAndUnchangedPhysicalValuesOnTheOriginalExterior

/-! The Faraday two-form is genuinely alternating in the signed room,
including at points not belonging to the original positive quadrant.
Taking its alternating part leaves the whole closed physical quadrant
and its zero face unchanged. The same four covariant rows and three
Ernst scalars may therefore be used on the actual signed section. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Matrix TopologicalSpace
open Tod4 SpinClifford SpinEnd ChartCovariance RestHarmonic StationaryRicci
open EMClassification.C30RSeatEnds
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]

private theorem tod2TheGenuinePhysicalMatrixAlternationActsOnAllRealVectors
    (g:Cov2)(z:E)(a:∀i j:Ix4,g z j i= -g z i j)(u v:E):
    chartB g z u v= -chartB g z v u:=by
  rw [chartB_eval,chartB_eval]
  simp only [←Finset.sum_neg_distrib]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [a i j]
  ring

theorem c30rTod2_the_verbatim_original_signed_writer_pays_all_alternating_Maxwell_and_Komar_fields_including_the_actual_finite_zero_face
    (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(N:RestActualOriginalPhysicalEndReceipt H τ)
    (X:E→M)(p:E)(p0:p 0=0)(p1:p 1=0)
    (raw:C30RTod2PrescribedFiniteWriterHasItsOwnActualRawPhysicalFields H X p):
    let K:=actualExteriorOne (fun q=>H.g q (H.T q))
    let forms:Ix4→MetricField M:=![H.F,actualOrientedDual N.orientation H.g H.F,K,actualOrientedDual N.orientation H.g K]
    ∃(O:Opens E)(g:Cov2)(V:E→E)(a b ψ:E→ℝ)(F:Ix4→Cov2),
      p∈O ∧ ContDiffOn ℝ ∞ V O ∧ (∀z∈O,actualFaceReflectLinear (V z)=V (actualFaceReflectLinear z)) ∧
      ContDiffOn ℝ ∞ a O ∧ ContDiffOn ℝ ∞ b O ∧ ContDiffOn ℝ ∞ ψ O ∧
      (∀i,ContDiffOn ℝ ∞ (chartB (F i)) O) ∧
      (∀z:E,∀i:Ix4,∀u v:E,chartB (F i) z u v= -chartB (F i) z v u) ∧
      (∀z∈O,0<z 0→0<z 1→ContMDiffAt STModel STModel ∞ X z ∧ X z∈H.outside ∧
        mfderiv STModel STModel X z (V z)=H.T (X z) ∧
        g z=restMassActualNativeSpacetimeTensorPull X H.g z ∧
        a z=N.electric (X z) ∧ b z=N.magnetic (X z) ∧ ψ z=N.twist (X z) ∧
        ∀i:Ix4,F i z=restMassActualNativeSpacetimeTensorPull X (forms i) z) ∧
      ∀z∈O,z 0=0→z 1=0→∀n v:E,n 2=0→n 3=0→v 0=0→v 1=0→∀i:Ix4,chartB (F i) z n v=0:=by
  intro K forms
  obtain ⟨W,g,f,V,pW,gTurn,fTurn,turn,mix,nd,slots,vs,phys⟩:=raw
  have anti(z:E)(hz:z∈W)(z0:0<z 0)(z1:0<z 1):(f z).transpose= -f z:=by
    rw [(phys z hz z0 z1).2.2.2.1]
    ext i j
    let a:=mfderiv STModel STModel X z (eAxis i)
    let b:=mfderiv STModel STModel X z (eAxis j)
    have S:=H.F_alt (X z) (a+b)
    change H.F (X z) (a+b) (a+b)=0 at S
    rw [map_add] at S
    simp only [_root_.add_apply,map_add] at S
    change H.F (X z) b a= -(H.F (X z) a b)
    linarith only [S,H.F_alt (X z) a,H.F_alt (X z) b]
  let fₐ:=originalFiniteFaceAlternatingRecord f
  obtain ⟨fa,fs,_,old⟩:=
    the_alternating_part_of_the_same_signed_four_dimensional_field_keeps_its_true_double_normal_reflection_and_full_physical_two_form_at_the_closed_wedge
      f f W (fun i j=>(slots i j).2) fTurn (fun _ _ _ _=>rfl) anti
  have trueMix(z:E)(hz:z∈W)(z0:z 0=0)(z1:z 1=0):
      c30rTod6PhysicalEndMixedRows g fₐ (writtenKillingTwo g V) z:=by
    have fix:fₐ z=f z:=old z hz z0.ge z1.ge
    intro s hs n t a b c d
    have e:=mix z hz z0 z1 s hs n t a b c d
    have dual:writtenFixedHodge g fₐ s z=writtenFixedHodge g f s z:=by
      rw [writtenFixedHodge_eq_physical,writtenFixedHodge_eq_physical,fix]
    have h₀:chartB fₐ z n t=chartB f z n t:=by simp only [chartB_eval,fix]
    have h₁:chartB (writtenFixedHodge g fₐ s) z n t=chartB (writtenFixedHodge g f s) z n t:=by
      simp only [chartB_eval,dual]
    exact ⟨h₀.trans e.1,h₁.trans e.2.1,e.2.2⟩
  have trueRead(z:E)(hz:z∈W)(z0:0<z 0)(z1:0<z 1):
      ContMDiffAt STModel STModel ∞ X z ∧ X z∈H.outside ∧
      g z=restMassActualNativeSpacetimeTensorPull X H.g z ∧
      fₐ z=restMassActualNativeSpacetimeTensorPull X H.F z ∧
      mfderiv STModel STModel X z (V z)=H.T (X z) ∧
      writtenKillingTwo g V z=restMassActualNativeSpacetimeTensorPull X K z:=by
    obtain ⟨xs,inDOC,gRead,fRead,VRead,KRead⟩:=phys z hz z0 z1
    exact ⟨xs,inDOC,gRead,(old z hz z0.le z1.le).trans fRead,VRead,KRead⟩
  obtain ⟨O,a,b,ψ,s,here,sub,sg,as,bs,ps,Rs,actual,mixed⟩:=
    c30rTod2_the_same_original_signed_raw_writer_has_its_actual_smooth_ernst_and_four_field_rows_in_one_common_open_room
      H N X g fₐ V W p pW p0 p1 nd (fun i j=>(slots i j).1) fs vs trueMix trueRead
  let F:=c30rTod6FourNativeRows g fₐ (writtenKillingTwo g V) s
  have transpose (z:E)(i k l:Ix4):F i z l k= -F i z k l:=by
    fin_cases i
    · exact congrArg (fun r:Matrix Ix4 Ix4 ℝ=>r k l) (fa z)
    · exact writtenFixedHodge_skew g fₐ s z _ _
    · change writtenKillingTwo g V z l k= -writtenKillingTwo g V z k l
      unfold writtenKillingTwo dOne
      ring
    · exact writtenFixedHodge_skew g (writtenKillingTwo g V) s z _ _
  refine ⟨O,g,V,a,b,ψ,F,here,vs.mono sub,(fun z hz=>turn z (sub hz)),as,bs,ps,Rs,?_,?_,mixed⟩
  · intro z i u v
    exact tod2TheGenuinePhysicalMatrixAlternationActsOnAllRealVectors (F i) z (transpose z i) u v
  · intro z hz z0 z1
    have p:=trueRead z (sub hz) z0 z1
    exact ⟨p.1,p.2.1,p.2.2.2.2.1,p.2.2.1,(actual z hz z0 z1).2⟩

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_verbatim_original_signed_writer_pays_all_alternating_Maxwell_and_Komar_fields_including_the_actual_finite_zero_face