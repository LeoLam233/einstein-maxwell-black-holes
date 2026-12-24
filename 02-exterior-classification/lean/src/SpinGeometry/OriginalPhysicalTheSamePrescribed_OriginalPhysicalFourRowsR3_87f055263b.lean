import C30RTod6TheSameChosenOrdinaryOrEitherMixedPositiveCapSuppliesOneTrueUnscaledSignedLorentzAndRotatingClockRoomAtEveryOriginalAngularMarkForItsOwnFinalSectionR2
import C30RSeatSpin.OriginalPhysicalTheSameOrdinaryOrMixedSignedWriterCarriesItsOwnEvenKillingFieldAndAllPhysicalErnstAndHodgeRows

/-! The genuine mixed writer already has the same smooth Maxwell and Komar
fields throughout its signed intersection. Retain vector parity and all four
zero mixed rows at every fixed angular foot, not only the named origin. -/
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinWeak Tod3.SpinClifford
open TopologicalSpace
open scoped BigOperators Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => ℝ×ℝ
local notation "Rr" => actualFaceReflectLinear
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

private theorem mixedPhysicalFourOnlySamePrescribed
    (H:ClassificationInput (M:=M) (S:=S))(Y:Ω×C→M)(κ η T a d:ℝ)(ep:0<η)(gt:1<a)(dp:0<d)
    (Φ:ℝ×C→C)(fc:Continuous Φ)(id₀:∀y,Φ (0,y)=y)
    (act:∀q∈truePositiveNormalSquare η,∀s:ℝ,
      (Real.exp (κ*s)*q.1,Real.exp (-(κ*s))*q.2)∈truePositiveNormalSquare η→∀y,
      Y ((Real.exp (κ*s)*q.1,Real.exp (-(κ*s))*q.2),Φ (s,y))=H.flow.eval s (Y (q,y)))
    (i:C)(A:OriginalCountedPhysicalRindlerPatch H Y κ i)
    (ret:∀q∈truePositiveNormalSquare d,(a*q.1,q.2/a)∈truePositiveNormalSquare d→∀y,
      H.flow.eval T (Y (q,y))=Y ((a*q.1,q.2/a),y)):
    let P:=fun w:ℝ×Ω=>A.θ (Φ (w.1,A.θ.symm w.2))
    let V:=genuineMaterialActionGenerator (originalErnstTwoNormalAction κ P)
    let p:=c30rTod5LiftArmScreen (A.θ i)
    let g:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric A.g)
    let F:=originalFiniteFaceAlternatingRecord (actualFaceNullBlendedMetric A.f)
    ∃O:Opens E,p∈O ∧ (O:Set E)⊆A.O ∧
      actualGraphFaceMetricPull g=g ∧ actualGraphFaceMetricPull F=F ∧
      (∀z∈O,Rr (V z)=V (Rr z)) ∧
      (∀z∈O,Rr z=z→c30rTod6PhysicalEndMixedRows g F (writtenKillingTwo g V) z) ∧
      (∀z∈O,(g z).det<0) ∧
      (∀k l,ContDiffOn ℝ ∞ (fun z=>g z k l) O ∧ ContDiffOn ℝ ∞ (fun z=>F z k l) O) ∧
      ContDiffOn ℝ ∞ V O ∧
      ∀z∈O,0<z 0→0<z 1→ ContMDiffAt STModel STModel ∞ A.X z ∧ A.X z∈H.outside ∧
        g z=restMassActualNativeSpacetimeTensorPull A.X H.g z ∧
        F z=restMassActualNativeSpacetimeTensorPull A.X H.F z ∧ mfderiv STModel STModel A.X z (V z)=H.T (A.X z) ∧
        writtenKillingTwo g V z=restMassActualNativeSpacetimeTensorPull A.X (actualExteriorOne (fun q=>H.g q (H.T q))) z:=by
  classical
  intro P V p g F
  obtain ⟨U,pu,au,_,sm,_,inv,lor,_,pos,_⟩:=
    the_original_physical_corner_admits_a_single_signed_lorentzian_electromagnetic_room_with_the_literal_metric_and_alternating_two_form_on_its_own_exterior_and_true_reflected_side H Y κ T a d gt dp i A ret
  obtain ⟨B,bo,pb,_,st,vs,gen⟩:=
    the_very_same_actual_positive_double_normal_patch_produces_its_signed_original_Killing_vector_with_its_two_genuine_normal_boosts_and_native_angular_time_derivative H Y κ η ep Φ fc id₀ act i A
  let O:Opens E:=U ⊓ ⟨B,bo⟩
  have po:p∈O:=⟨pu,pb⟩
  have lu:(O:Set E)⊆U:=fun _ hz=>hz.1
  have rb:(O:Set E)⊆B:=fun _ hz=>hz.2
  have gs(k l:Ix4):ContDiffOn ℝ ∞ (fun z=>g z k l) O:=(sm k l).1.mono lu
  have vsm:ContDiffOn ℝ ∞ V O:=vs.mono rb
  have orient(z:E)(hz:z∈O):Rr (V z)=V (Rr z):=
    c30rTod6_the_original_stationary_generator_is_even_as_a_vector_on_the_true_signed_mixed_room κ P z (st z (rb hz))
  have four(q:E)(qo:q∈O)(qfix:Rr q=q):c30rTod6PhysicalEndMixedRows g F (writtenKillingTwo g V) q:=by
    have kp:=c30rTod6_the_genuine_Komar_two_form_has_no_mixed_slots_at_the_virtual_or_actual_center
      g V O O.isOpen q qo qfix inv.1 (fun z hz=>orient z hz) gs vsm
    exact c30rTod6_all_four_measured_forms_kill_the_two_normal_directions_against_every_angular_tangent
      g F (writtenKillingTwo g V) q (lor q (lu qo)).1
      (c30rTod6_the_actual_signed_invariant_form_has_no_mixed_slots_at_its_own_zero_normal_axis g q qfix inv.1)
      (c30rTod6_the_actual_signed_invariant_form_has_no_mixed_slots_at_its_own_zero_normal_axis F q qfix inv.2) kp
  let U₀:Set E:=(O:Set E)∩{z|0<z 0 ∧ 0<z 1}
  have uo:IsOpen U₀:=O.isOpen.inter ((isOpen_lt continuous_const (axisRead 0).continuous).inter (isOpen_lt continuous_const (axisRead 1).continuous))
  have uU:U₀⊆O:=fun _ hz=>hz.1
  have Xsm(z:E)(hz:z∈O)(h0:0<z 0)(h1:0<z 1):ContMDiffAt STModel STModel ∞ A.X z:=
    (A.positive_room z (au (lu hz)) h0 h1).1.1
  have js:ContMDiffOn STModel STModel ∞ A.X U₀:=fun z hz=>(Xsm z hz.1 hz.2.1 hz.2.2).contMDiffWithinAt
  have phys:=the_genuine_original_Komar_form_on_a_signed_or_completed_end_is_the_actual_exterior_derivative_of_its_own_written_stationary_covector_on_every_true_positive_point H A.X U₀ uo js g V
    (fun k l=>(gs k l).mono uU) (vsm.mono uU)
    (fun z hz=>(pos z (lu hz.1) hz.2.1 hz.2.2).2.2.1) (fun z hz=>gen z (rb hz.1) hz.2.1 hz.2.2)
  refine ⟨O,po,lu.trans au,inv.1,inv.2,orient,four,fun z hz=>(lor z (lu hz)).1,
    fun k l=>⟨gs k l,(sm k l).2.mono lu⟩,vsm,?_⟩
  intro z hz h0 h1
  obtain ⟨out,_,met,em⟩:=pos z (lu hz) h0 h1
  exact ⟨Xsm z hz h0 h1,out,met,em,gen z (rb hz) h0 h1,phys ⟨hz,h0,h1⟩⟩

end
end EMClassification.C30RSeatEnds
/-! On either actual mixed receiving mark use one prescribed
Rindler writer for both the physical shape sector and its original
stationary, electromagnetic and Komar data. The raw angular
relabeling is the very same original mark, and the return on the
same two axes is obtained from its own genuine stationary period. -/
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix TopologicalSpace
open ClassificationInput Tod4 WedgeEdge Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.StationaryRicci Tod3.Recovery
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Rr" => actualFaceReflectLinear
variable {M S C D:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  [TopologicalSpace C][TopologicalSpace D]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

theorem c30rTod2_the_very_same_original_mixed_patch_has_its_true_positive_material_sector_and_its_original_full_signed_Killing_and_Maxwell_rows
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (gap:∀q:C30RBase H,c30rOriginalF H (N.product (0,q)).val<1)
    (e:OpenPartialHomeomorph (C30RBase H) (ℝ×C))(mark:C≃ₜD)(J:Ω×D→M)(act:StationaryFlow C)
    (κ T η lo:ℝ)(kp:0<κ)(tp:0<T)(ep:0<η)
    (ac:Continuous (fun p:ℝ×C=>act.eval p.1 p.2))(per:∀y,act.eval T y=y)
    (action:∀p∈truePositiveNormalSquare η,∀s:ℝ,
      (Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀w,
      J ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),mark (act.eval s w))=H.flow.eval s (J (p,mark w)))
    (event:∀s>lo,∀y,(N.product (0,e.symm (s,y))).val=J ((Real.exp (-s),Real.exp (-s)),mark y))
    (i:D)(A:OriginalCountedPhysicalRindlerPatch H J κ i)(W:OriginalCountedSignedSharpRindlerRoom Qe N A)
    (atI:i∈A.near):
    let Φ:=fun p:ℝ×D=>mark (act.eval p.1 (mark.symm p.2))
    let P:=fun q:ℝ×Ω=>A.θ (Φ (q.1,A.θ.symm q.2))
    let V:=genuineMaterialActionGenerator (originalErnstTwoNormalAction κ P)
    let p:=c30rTod5LiftArmScreen (A.θ i)
    let g:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric A.g)
    let F:=originalFiniteFaceAlternatingRecord (actualFaceNullBlendedMetric A.f)
    C30RTod6SamePhysicalPositiveSectorForAnOriginalUncutEnd Qe N e
      (mark.toOpenPartialHomeomorph.trans A.θ) act A.X W.g A.g W.O κ 1 1 1 lo (A.θ i) ∧
    ∃O:Opens E,p∈O ∧ (O:Set E)⊆A.O ∧
      actualGraphFaceMetricPull g=g ∧ actualGraphFaceMetricPull F=F ∧
      (∀z∈O,Rr (V z)=V (Rr z)) ∧
      (∀z∈O,Rr z=z→c30rTod6PhysicalEndMixedRows g F (writtenKillingTwo g V) z) ∧
      (∀z∈O,(g z).det<0) ∧
      (∀k l,ContDiffOn ℝ ∞ (fun z=>g z k l) O ∧ ContDiffOn ℝ ∞ (fun z=>F z k l) O) ∧
      ContDiffOn ℝ ∞ V O ∧
      ∀z∈O,0<z 0→0<z 1→ ContMDiffAt STModel STModel ∞ A.X z ∧ A.X z∈H.outside ∧
        g z=restMassActualNativeSpacetimeTensorPull A.X H.g z ∧
        F z=restMassActualNativeSpacetimeTensorPull A.X H.F z ∧ mfderiv STModel STModel A.X z (V z)=H.T (A.X z) ∧
        writtenKillingTwo g V z=restMassActualNativeSpacetimeTensorPull A.X (actualExteriorOne (fun q=>H.g q (H.T q))) z:=by
  intro Φ P V p g F
  refine ⟨the_same_physical_mixed_arm_pays_the_single_unscaled_signed_receiver_and_its_complete_material_time_range
    N Qe qa qb qψ gap e mark J act κ T η lo kp tp ep ac per action event i A W atI,?_⟩
  have fc:Continuous Φ:=mark.continuous.comp (ac.comp (continuous_fst.prodMk (mark.symm.continuous.comp continuous_snd)))
  have id₀(x:D):Φ (0,x)=x:=by simp [Φ,act.zero]
  have pe(x:D):Φ (T,x)=x:=by simp [Φ,per]
  have mv:∀p∈truePositiveNormalSquare η,∀s:ℝ,
      (Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀v,
        J ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),Φ (s,v))=H.flow.eval s (J (p,v)):=by
    intro q hq s hs v
    simpa only [Φ,mark.apply_symm_apply] using action q hq s hs (mark.symm v)
  let a:=Real.exp (κ*T)
  have ag:1<a:=Real.one_lt_exp_iff.mpr (mul_pos kp tp)
  have ret:∀q∈truePositiveNormalSquare η,(a*q.1,q.2/a)∈truePositiveNormalSquare η→∀y,
      H.flow.eval T (J (q,y))=J ((a*q.1,q.2/a),y):=by
    intro q hq h y
    have q₀:(Real.exp (κ*T)*q.1,Real.exp (-(κ*T))*q.2)=(a*q.1,q.2/a):=by
      exact Prod.ext rfl (by simp [a,Real.exp_neg,div_eq_mul_inv,mul_comm])
    have hit:(Real.exp (κ*T)*q.1,Real.exp (-(κ*T))*q.2)∈truePositiveNormalSquare η:=q₀.symm ▸ h
    have h₀:=mv q hq T hit y
    rw [q₀,pe] at h₀
    exact h₀.symm
  exact mixedPhysicalFourOnlySamePrescribed
    H J κ η T a η ep ag ep Φ fc id₀ mv i A ret

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod2_the_very_same_original_mixed_patch_has_its_true_positive_material_sector_and_its_original_full_signed_Killing_and_Maxwell_rows
