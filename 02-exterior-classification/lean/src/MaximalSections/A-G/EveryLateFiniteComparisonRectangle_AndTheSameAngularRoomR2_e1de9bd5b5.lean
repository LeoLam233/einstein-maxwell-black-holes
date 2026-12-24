import C30RTod5TheSameFixedFiniteRindlerRectangleRemainsInsideItsOriginalPositiveMaterialOrbitAndAngularDomainAtAllLateScalesR2

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel

/-- The literal fixed comparison rectangle has one open flight room.
Both physical flight domains use the genuinely written radius and
normal units, and the bounds on the receiving coordinates live on
the entire neighborhood, not just at the selected angular center. -/
theorem c30rTod5_the_same_physical_finite_comparison_rectangle_has_its_actual_open_flight_room_on_every_later_true_scale
    (D:Set Ω)(Do:IsOpen D)(y₀:Ω)(yD:y₀∈D)(B R A l κ η:ℝ)
    (A0:0≤A)(kp:0<κ)(ηp:0<η):
    let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A
    ∃δ>0,∀y∈closedBall y₀ δ,∀ε∈Ioc (0:ℝ) δ,
      ∃W:Set E,IsOpen W ∧ Z⊆W ∧
        ∀z∈W,
          let r:=c30rTod5FiniteZoomMaterialRadius ε z
          let t:=axisRead 0 z
          let ang:=c30rTod5FiniteZoomMaterialAngle y ε z
          l< -Real.log r ∧ ang∈D ∧ 0<r ∧ (κ/2)*r^2<η ∧ r∈Ioo (0:ℝ) η ∧
            (r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η:=by
  intro Z
  obtain ⟨b,bp,flight⟩:=
    c30rTod5_the_actual_small_finite_radius_lies_in_both_original_ordinary_and_mixed_positive_flight_domains
      κ η (B+1) kp ηp
  obtain ⟨δ,δp,buf⟩:=
    c30rTod5_the_original_deep_finite_comparison_rectangle_has_one_uniform_physical_radius_and_angle_buffer_for_every_small_zoom
      D Do y₀ yD B R A l b A0 bp
  refine ⟨δ,δp,?_⟩
  intro y Y ε ep
  let r:=c30rTod5FiniteZoomMaterialRadius ε
  let t:=axisRead 0
  let ang:=c30rTod5FiniteZoomMaterialAngle y ε
  let V:=r ⁻¹' Ioo (0:ℝ) b
  let U:=V∩(fun z=> -Real.log (r z)) ⁻¹' Ioi l
  let W:=U∩ang ⁻¹' D∩(t ⁻¹' Ioo (-(B+1)) (B+1))
  have rc:Continuous r:=continuous_const.mul (axisRead 1).continuous
  have tc:Continuous t:=(axisRead 0).continuous
  have ac:Continuous ang:=by
    have C:Continuous (fun _:E=>ε):=continuous_const
    have A:Continuous (fun z:E=>(axisRead 2 z,axisRead 3 z)):=(axisRead 2).continuous.prodMk (axisRead 3).continuous
    exact continuous_const.add (C.smul A)
  have Vo:IsOpen V:=isOpen_Ioo.preimage rc
  have lc:ContinuousOn (fun z=> -Real.log (r z)) V:=by
    intro z hz
    have rp:0<r z:=hz.1
    exact (((Real.continuousAt_log rp.ne').comp rc.continuousAt).neg).continuousWithinAt
  have Uo:IsOpen U:=lc.isOpen_inter_preimage Vo isOpen_Ioi
  have Wo:IsOpen W:=(Uo.inter (Do.preimage ac)).inter (isOpen_Ioo.preimage tc)
  refine ⟨W,Wo,?_,?_⟩
  · intro z Zz
    obtain ⟨rp,rb,deep,angled⟩:=buf y Y ε ep z Zz
    have th:|t z|≤B:=abs_le.mpr Zz.1
    have tt:t z∈Ioo (-(B+1)) (B+1):=by
      apply abs_lt.mp
      exact th.trans_lt (by linarith : B<B+1)
    exact ⟨⟨⟨⟨rp,rb⟩,deep⟩,angled⟩,tt⟩
  · intro z zz
    have rr:r z∈Ioo (0:ℝ) b:=zz.1.1.1
    have tt:|t z|≤B+1:=(abs_lt.mpr zz.2).le
    exact ⟨zz.1.1.2,zz.1.2,rr.1,flight _ rr _ tt⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_physical_finite_comparison_rectangle_has_its_actual_open_flight_room_on_every_later_true_scale
