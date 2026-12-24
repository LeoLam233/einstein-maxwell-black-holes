import C30RTod6TheSameOrdinaryGaussianEndInBothTimeOrientationsSuppliesItsPhysicalBoostAndItsAngularVelocityOnTheWholeGenuinePositiveWriter

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric TopologicalSpace C30RSeatEnds ClassificationInput WedgeEdge
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "A" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,A)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace A C][IsManifold I₂ ∞ C]
  {H:ClassificationInput (M:=M) (S:=S)}

/-- Use the actual normalized ordinary Gaussian writer of this
particular marked end and its original angular motion, with its
true time sign. The field is smooth on a genuine signed room but
only its positive part is identified with the spacetime Killing
field. -/
theorem c30rTod5_the_same_actual_ordinary_positive_gravity_mark_has_its_original_smooth_Killing_boost_and_true_two_normal_legs_in_a_single_signed_room
    (J:ℝ→ℝ×C→M)(P:StationaryFlow C)(up:Bool)(κ T η:ℝ)(kp:0<κ)(ηp:0<η)
    (ps:ContMDiff (RModel.prod I₂) I₂ ∞ (fun p:ℝ×C=>P.eval p.1 p.2))(P0:∀y,P.eval 0 y=y)
    (i:C)(A₁:ActualNativeGaussianFermiWriter H J κ T i)
    (hC:c30rTod5LiftArmScreen ((chartAt A i) i)∈A₁.O):
    let σ:=orientedStationaryTime up 1
    let β:=κ*σ
    let X:=actualArmSpacetimeRead J κ i
    (∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,H.flow.eval t (J r v)=J r (v.1+σ*t,P.eval (σ*t) v.2))→
    ∃O:Set E,IsOpen O ∧ c30rTod5LiftArmScreen ((chartAt A i) i)∈O ∧ ∃V:E→E,
      ContDiffOn ℝ ∞ V O ∧ (∀z∈O,V z 0=β*z 0 ∧ V z 1= -(β*z 1)) ∧
      ∀z∈O,0<z 0→0<z 1→ContMDiffAt NativeSpaceTimeModel STModel ∞ X z ∧ X z∈H.outside ∧
        mfderiv NativeSpaceTimeModel STModel X z (V z)=H.T (X z):=by
  intro σ β X flight
  let a:=chartAt A i
  let π:E→L[ℝ]A:=(axisRead 2).prod (axisRead 3)
  let r:=fun z:E=>κ*z 0*z 1/2
  let O:Set E:=((A₁.O:Set E)∩{z:E|r z<η})∩π ⁻¹' a.target
  have rc:Continuous r:=(continuous_const.mul (axisRead 0).continuous |>.mul (axisRead 1).continuous).div_const 2
  have Oo:IsOpen O:=(A₁.O.isOpen.inter (isOpen_lt rc continuous_const)).inter (a.open_target.preimage π.continuous)
  have cO:c30rTod5LiftArmScreen (a i)∈O:=by
    refine ⟨⟨hC,?_⟩,?_⟩
    · simpa [r,c30rTod5LiftArmScreen,eAxis] using ηp
    · simpa [a,π,c30rTod5LiftArmScreen,eAxis,axisRead] using a.map_source (mem_chart_source A i)
  let F:=originalSignedAngularBoostInTheTrueMaterialPlane up κ (fun p:ℝ×C=>P.eval p.1 p.2) i
  let K:=genuineMaterialActionGenerator F
  have Fz(z:E)(hz:z∈O):=
    the_two_real_normal_axes_and_the_actual_angular_motion_give_a_smooth_stationary_action_on_the_whole_signed_arm_room_and_the_identical_original_flow_on_its_positive_part
      H J up κ kp.ne' (fun p:ℝ×C=>P.eval p.1 p.2) ps P0 i z hz.2
  let W:Set E:=O∩{z:E|0<z 0 ∧ 0<z 1}
  have xw(z:E)(hz:z∈W):
      ContMDiffAt NativeSpaceTimeModel STModel ∞ X z ∧ X z∈H.outside:=by
    have p:=A₁.raw z hz.1.1.1 hz.2.1 hz.2.2
    exact ⟨p.1.1,p.2.1⟩
  have time(s:ℝ):σ*orientedStationaryTime up s=s:=by cases up <;> simp [σ,orientedStationaryTime]
  obtain ⟨sm,push⟩:=
    the_true_stationary_action_of_a_material_end_pays_the_entire_smooth_written_generator_without_postulating_a_signed_continuation_of_the_physical_vector
      H X F O W (fun z hz=>(Fz z hz).1) inter_subset_left (fun z hz=>(xw z hz).1)
      (fun z hz=>(Fz z hz.1).2.1) (by
        intro z hz
        apply (Fz z hz.1).2.2 hz.2.1 hz.2.2
        intro s
        have rz:0<r z:=by
          dsimp only [r]
          exact div_pos (mul_pos (mul_pos kp hz.2.1) hz.2.2) (by norm_num)
        have p:=flight (r z) ⟨rz,hz.1.1.2⟩ (Real.log (z 0)/κ,a.symm (z 2,z 3)) (orientedStationaryTime up s)
        rw [time s] at p
        exact p.symm)
  refine ⟨O,Oo,cO,K,sm,?_,fun z hz p q=>⟨(xw z ⟨hz,p,q⟩).1,(xw z ⟨hz,p,q⟩).2,push z ⟨hz,p,q⟩⟩⟩
  intro z hz
  let f:ℝ→ℝ×E:=fun s=>(s,z)
  have fd:HasDerivAt f ((1:ℝ),(0:E)) 0:=(hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) z)
  have b:HasDerivAt (F∘f) (K z) 0:=(((Fz z hz).1.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt 0 fd
  have d₀:HasDerivAt (fun t:ℝ=>(F (t,z)) 0) (K z 0) 0:=(axisRead 0).hasFDerivAt.comp_hasDerivAt 0 b
  have d₁:HasDerivAt (fun t:ℝ=>(F (t,z)) 1) (K z 1) 0:=(axisRead 1).hasFDerivAt.comp_hasDerivAt 0 b
  have read(t:ℝ):κ*orientedStationaryTime up t=β*t:=by
    cases up <;> simp [β,σ,orientedStationaryTime] <;> ring
  have p₀:HasDerivAt (fun t:ℝ=>(F (t,z)) 0) (β*z 0) 0:=by
    simpa [F,originalSignedAngularBoostInTheTrueMaterialPlane,nativeArmNormalCoord,eAxis,read] using
        (((hasDerivAt_id (0:ℝ)).const_mul β).exp.mul_const (z 0))
  have p₁:HasDerivAt (fun t:ℝ=>(F (t,z)) 1) (-(β*z 1)) 0:=by
    simpa [F,originalSignedAngularBoostInTheTrueMaterialPlane,nativeArmNormalCoord,eAxis,read,neg_mul] using
      (((hasDerivAt_id (0:ℝ)).const_mul β).neg.exp.mul_const (z 1))
  exact ⟨d₀.unique p₀,d₁.unique p₁⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_ordinary_positive_gravity_mark_has_its_original_smooth_Killing_boost_and_true_two_normal_legs_in_a_single_signed_room
