import C30RTod5EveryRindlerReceivingAngleIsActuallySmoothInTheExactRegisteredClockZeroSectionOfItsOwnCountedEnd
import C30RTod5TheActualMatchedRimPacketsGiveTheWholeCofinalFillingAtlasTogetherWithTheExactPhysicalCappingAndSwitchScales

namespace EMClassification.Tod4
open Set Filter Function Topology
open C30RSeatEnds Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S]
 [ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

private theorem genuine_restriction_has_the_same_both_local_map_germs
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
    (e:OpenPartialHomeomorph C Ω)(U:Set C)(Uo:IsOpen U)(Us:U⊆e.source)
    (es:ContMDiffOn I₂ I₂ ∞ e U)
    (ei:ContMDiffOn I₂ I₂ ∞ e.symm (e.symm ⁻¹' U∩e.target)) :
    let k:=e.restr U
    k.source=U ∧ k.target=e.symm ⁻¹' U∩e.target ∧
      (∀y,k y=e y) ∧ (∀z,k.symm z=e.symm z) ∧
      ContMDiffOn I₂ I₂ ∞ k k.source ∧ ContMDiffOn I₂ I₂ ∞ k.symm k.target :=by
  intro k
  have s:k.source=U:=(e.restr_source' U Uo).trans (inter_eq_right.mpr Us)
  have t:k.target=e.symm ⁻¹' U∩e.target:=by
    change e.target∩e.symm ⁻¹' interior U=e.symm ⁻¹' U∩e.target
    rw [Uo.interior_eq,inter_comm]
  refine ⟨s,t,fun _=>rfl,fun _=>rfl,?_,?_⟩
  · rw [s]
    exact es
  · rw [t]
    exact ei

/-- It is possible to install the cap in the actual Rindler receiving
angles themselves. These are restricted only to their true material
neighbourhoods. The old quotient labels, matched stationary clock,
and type of the original source are left untouched. -/
theorem c30rTod5_an_actual_mixed_rindler_cover_supplies_the_literal_two_smooth_directions_of_every_registered_cap_angle
    {C K I:Type*}[TopologicalSpace C][TopologicalSpace K]
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)
    {book:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) I}{i:I}
    (W:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=C) book i)
    (l:ℝ)(late:W.cut≤l)(mark:C≃ₜK)(G:Ω×K→M)(κ:ℝ)
    (A:∀j:K,OriginalCountedPhysicalRindlerPatch H G κ j)
    (event:∀s>l,∀y:C,(N.product (0,W.chart.symm (s,y))).val=
      G ((Real.exp (-s),Real.exp (-s)),mark y)) :
    letI:ChartedSpace Ω C:=W.charted
    ∃θ:C→OpenPartialHomeomorph C Ω,∀ y:C,
      (θ y).source=mark ⁻¹' (A (mark y)).near ∧
      y∈(θ y).source ∧
      (∀z,(θ y) z=(A (mark y)).θ (mark z)) ∧
      (∀z,(θ y).symm z=mark.symm ((A (mark y)).θ.symm z)) ∧
      ContMDiffOn I₂ I₂ ∞ (θ y) (θ y).source ∧
      ContMDiffOn I₂ I₂ ∞ (θ y).symm (θ y).target:=by
  letI:ChartedSpace Ω C:=W.charted
  letI:IsManifold I₂ ∞ C:=W.manifold
  let e(y:C):OpenPartialHomeomorph C Ω:=c30rTod5RindlerOnTheSameOriginalAngle mark (A (mark y)).θ
  let B(y:C):Set C:=mark ⁻¹' (A (mark y)).near
  let θ(y:C):OpenPartialHomeomorph C Ω:=(e y).restr (B y)
  refine ⟨θ,?_⟩
  intro y
  have bo:IsOpen (B y):=(A (mark y)).open_near.preimage mark.continuous
  have H₀:=c30rTod5_the_real_clock_zero_registration_makes_each_mixed_rindler_receiving_angle_smooth_at_every_label_it_reads
    N W.chart W.low l (W.deep.le.trans late) W.target W.smooth mark G κ (A (mark y)) event
  obtain ⟨s,_,_,_,forward,backward⟩:=genuine_restriction_has_the_same_both_local_map_germs (e y) (B y) bo H₀.1 H₀.2.1 H₀.2.2
  exact ⟨s,s.symm ▸ (A (mark y)).center,fun _=>rfl,fun _=>rfl,forward,backward⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_an_actual_mixed_rindler_cover_supplies_the_literal_two_smooth_directions_of_every_registered_cap_angle
