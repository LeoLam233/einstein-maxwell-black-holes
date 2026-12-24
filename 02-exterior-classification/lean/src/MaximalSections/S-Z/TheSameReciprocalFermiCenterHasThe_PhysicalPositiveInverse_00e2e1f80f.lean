import C30RTod5TheSameReciprocalMaterialGaugeHasAnActualSmoothInverseAndFullRankAtEachOfItsOwnAngles
import C30RTod5TheActualContinuousCompletedArmHasItsOwnStrictPositiveScreenAtItsMissingVertexFromTheAdjacentPhysicalLorentzMetricR3
import C30RTod5ARealPositiveFermiCompositionHasItsExactCompletedMetricPullbackAndItsOwnSmoothPhysicalInverseR3
import C30RTod5ContinuityOfTheCompletedMetricAndTheOriginalFutureBalancedFlightGiveTheActualMixedClockApertureOnOnlyThePhysicalQuadrantR5

namespace EMClassification.C30RSeatEnds
open Set Function Filter Metric Topology WedgeEdge ClassificationInput Tod4 Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "E" => C30RTod5BalancedNormalCoord
local notation "Ω" => (ℝ×ℝ)
local notation "I₄" => 𝓘(ℝ,E)

variable {M S C:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [TopologicalSpace C] [ChartedSpace Ω C] [IsManifold 𝓘(ℝ,Ω) ∞ C]

set_option maxHeartbeats 700000 in
/-- The two original coordinate normalizations meet at the same native
Fermi center, with a strict screen. The physical interpretation remains
restricted to the actual open positive quadrant. -/
theorem c30rTod5_the_exact_native_reciprocal_fermi_angle_gauge_has_its_own_continuous_completed_pairing_strict_screen_and_original_positive_spacetime_inverse
    (H:ClassificationInput (M:=M) (S:=S)) (J:ℝ→ℝ×C→M) (κ T:ℝ) (i:C)
    (D:ActualNativeGaussianFermiWriter H J κ T i) (s:Bool)
    (a:Ω→ℝ) (V:Set Ω) (Vo:IsOpen V) (As:ContDiffOn ℝ ∞ a V) (Ap:∀y∈V,0<a y)
    (y₀:Ω) (yV:y₀∈V) (same:nativeArmOriginalCenter i=c30rTod5LiftArmScreen y₀)
    :
    let x₀:E:=(0,(0,y₀))
    let Z:=c30rTod5ReciprocalFermiCoordinate s a
    let F:=actualArmSpacetimeRead J κ i ∘ D.e ∘ Z
    ∃ U:Set E,∃g:E→E→L[ℝ]E→L[ℝ]ℝ,IsOpen U ∧ x₀∈U ∧
       Continuous (fun z:↥U×E=>g z.1.val z.2 z.2) ∧
       Continuous (fun z:↥U×E=>g z.1.val z.2 (1,(-1,0))) ∧
       (∃ν>0,∃h:Ω→L[ℝ]Ω→L[ℝ]ℝ,(∀v,v≠0→0<h v v)∧
           ∀u v:E,g x₀ u v=ν*(u.1*v.2.1+u.2.1*v.1)+h u.2.2 v.2.2) ∧
       ∀z∈U,0<z.1→0<z.2.1→
         (∃K:OpenPartialHomeomorph E M,z∈K.source∧F=ᶠ[𝓝 z]K∧
           ContMDiffAt I₄ STModel ∞ F z ∧ ContMDiffAt STModel I₄ ∞ K.symm (F z)) ∧
         ∀u v:E,H.g (F z) (mfderiv I₄ STModel F z u) (mfderiv I₄ STModel F z v)=g z u v := by
  classical
  intro x₀ Z F
  let p:=nativeArmOriginalCenter i
  let Y:Set E:=(fun z:E=>z.2.2) ⁻¹' V
  have cY:Continuous (fun z:E=>z.2.2):=continuous_snd.comp continuous_snd
  have Yo:IsOpen Y:=Vo.preimage cY
  have xY:x₀∈Y:=yV
  obtain ⟨sm,rows⟩:=c30rTod5_the_two_named_original_signed_normal_coordinates_keep_their_literal_positive_germ_and_smooth_reciprocal_gauge s a V Vo As Ap
  have Zp:Z x₀=p:=(c30rTod5_the_reciprocal_native_arm_gauge_differentiates_to_the_exact_two_normal_scales_and_unchanged_angle_at_the_vertex s a y₀ (As.contDiffAt (Vo.mem_nhds yV)) (Ap y₀ yV)).1.trans same.symm
  have rank:=c30rTod5_the_true_reciprocal_material_normal_gauge_keeps_full_coordinate_rank_everywhere_in_its_native_angle_room s a V Vo As Ap
  have pos(z:E)(zY:z∈Y)(r:0<z.1)(q:0<z.2.1):0<Z z 0∧0<Z z 1:=by
    obtain ⟨h,j,_⟩:=rows z
    rw [h,j]
    have u:=mul_pos r (Ap _ zY)
    have v:=mul_pos q (inv_pos.mpr (Ap _ zY))
    cases s <;> simp only [Bool.false_eq_true,if_false,if_true] <;> exact ⟨by assumption,by assumption⟩
  obtain ⟨U,Uo,xU,_,GQ,GW,block,physical⟩:=
    c30rTod5_a_real_fermi_normal_composition_has_the_literal_completed_metric_continuity_and_actual_regular_positive_pullback
      H J κ T i D Z x₀ Y Yo xY sm Zp pos rank
  let W:=D.e∘Z
  let g(z:E):E→L[ℝ]E→L[ℝ]ℝ:=
    (chartB D.G (W z)).bilinearComp (fderiv ℝ W z) (fderiv ℝ W z)
  obtain ⟨Spos,split⟩:=c30rTod5_the_missing_vertex_of_the_actual_native_arm_has_a_strict_positive_screen_and_the_same_split_null_block H J κ T i D
  let L₂:Ω→L[ℝ]SpaceTimeModel:=
    (ContinuousLinearMap.toSpanSingleton ℝ (eAxis 2)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)+
    (ContinuousLinearMap.toSpanSingleton ℝ (eAxis 3)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let γ:Ω→L[ℝ]Ω→L[ℝ]ℝ:=(chartB D.G p).bilinearComp L₂ L₂
  have signedRows(u:E):
      let d:=fderiv ℝ Z x₀ u
      d 0=(if s then u.1*a y₀ else u.2.1*(a y₀)⁻¹) ∧
      d 1=(if s then u.2.1*(a y₀)⁻¹ else u.1*a y₀) ∧
      (d 2,d 3)=u.2.2 := by
    intro d
    have j:=(c30rTod5_the_reciprocal_native_arm_gauge_differentiates_to_the_exact_two_normal_scales_and_unchanged_angle_at_the_vertex
      s a y₀ (As.contDiffAt (Vo.mem_nhds yV)) (Ap y₀ yV)).2 u
    change d=_ at j
    rw [j]
    cases s <;> simp [c30rTod5OrientedArmAxis,c30rTod5LiftArmScreen,eAxis]
  have zero:∃ν>0,∃h:Ω→L[ℝ]Ω→L[ℝ]ℝ,(∀v,v≠0→0<h v v)∧
     ∀u v:E,g x₀ u v=ν*(u.1*v.2.1+u.2.1*v.1)+h u.2.2 v.2.2 := by
    refine ⟨1/2,by norm_num,γ,?_ ,?_⟩
    · intro v vn
      exact Spos v vn
    · intro u v
      let du:=fderiv ℝ Z x₀ u
      let dv:=fderiv ℝ Z x₀ v
      obtain ⟨uA,uB,uY⟩:=signedRows u
      obtain ⟨vA,vB,vY⟩:=signedRows v
      calc
        g x₀ u v=chartB D.G p du dv:=block u v
        _=(du 0*dv 1+du 1*dv 0)/2+γ u.2.2 v.2.2 :=by
          have e:=split du dv
          rw [uY,vY] at e
          exact e
        _=_:=by
          rw [uA,uB,vA,vB]
          have aa:a y₀≠0:=(Ap _ yV).ne'
          cases s <;> simp only [Bool.false_eq_true,if_false,if_true] <;> field_simp [aa] <;> ring
  exact ⟨U,g,Uo,xU,GQ,GW,zero,fun z hz x y=>(physical z hz x y).2⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_exact_native_reciprocal_fermi_angle_gauge_has_its_own_continuous_completed_pairing_strict_screen_and_original_positive_spacetime_inverse