import C30RSeatEndsTheTrueOriginalStationaryKillingVectorInEveryDilatedCorotatingExtremeChartIsExactlyItsSmallTimeLegAndTheUnalteredPhysicalAngularVelocityWithNoRadialTerm
import C30RTod5TheAlreadyCountedZeroGravityEndSuppliesOneActualFixedAlphaMeasurementBaseBeforeAnyLateNativeRoot

namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace C30RSeatEnds
open Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
  [TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- In the genuine fixed-alpha end the *same original generator*, written in
these coordinates, is its zero-scale angular value plus epsilon times one
fixed smooth column.  Every ambient derivative has the same linear error. -/
theorem c30rTod6_the_identical_original_Killing_field_in_its_fixed_alpha_extreme_coordinates_has_its_smooth_angular_limit_in_every_ambient_derivative
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:OpenPartialHomeomorph Q (ℝ×C))(rot:StationaryFlow C)(l:ℝ)
    (B:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e rot l)(i:C):
    let a:=chartAt Ω i
    let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange a B.Φ (-1)
    let Ψi:=c30rTod5OriginalFixedAlphaCoordinateChange a B.Φ (-(-1:ℝ))
    let U:=c30rTod5OriginalFixedAlphaCoordinateRoom a B.Φ (-1)
    let σ:=orientedStationaryTime B.up 1
    let gen:=fun t:Ω=>fderiv ℝ (fun w:ℝ×Ω=>a (rot.eval (orientedStationaryTime B.up w.1) (a.symm w.2))) (0,t) (1,0)
    let raw:=fun ε (v:E)=>(ε*σ) • eAxis 0+(gen (chargedGaussianAngleProjection v)).1 • eAxis 2+(gen (chargedGaussianAngleProjection v)).2 • eAxis 3
    let T:=fun ε z=>fderiv ℝ Ψi (Ψ z) (raw ε (Ψ z))
    let axis:=fun z=>fderiv ℝ Ψi (Ψ z) (σ • eAxis 0)
    IsOpen U ∧ ContDiffOn ℝ ∞ (T 0) U ∧ ContDiffOn ℝ ∞ axis U ∧
    (∀ε:ℝ,T ε=T 0+ε • axis) ∧
    ∀K:Set E,IsCompact K→K⊆U→∀n:ℕ,∃b≥0,∀ε∈Icc (0:ℝ) 1,∀z∈K,
      ‖iteratedFDeriv ℝ n (T ε) z‖≤b ∧ ‖iteratedFDeriv ℝ n (T ε-T 0) z‖≤b*ε:=by
  intro a Ψ Ψi U σ gen raw T axis
  have asC:ContMDiffOn I₂ I₂ ∞ a a.source:=contMDiffOn_chart (I:=I₂) (n:=∞) (x:=i)
  obtain ⟨Uo,Vo,ψ,ψi,inv,ax,_⟩:=c30rTod5_the_actual_extreme_fixed_alpha_rechart_is_smooth_with_its_true_inverse_and_keeps_the_original_time_and_radius
       a B.Φ (-1) B.φS asC (B.inverseAngle i) B.φ₀ B.φa
  have motion(r:ℝ)(hr:r∈Ioo (0:ℝ) B.η)(v s:ℝ)(y:C):
      B.J r (v+s,rot.eval s y)=H.flow.eval (orientedStationaryTime B.up s) (B.J r (v,y)):=by
    have h:=B.flight r hr (v,y) (orientedStationaryTime B.up s)
    cases hu:B.up <;> simpa [hu,orientedStationaryTime] using h.symm
  obtain ⟨rr,split,_⟩:=the_actual_stationary_generator_on_each_true_dilated_corotating_extreme_room_is_the_signed_small_time_leg_and_the_unchanged_smooth_angular_generator
      H B.J B.up (fun t:ℝ×C=>rot.eval t.1 t.2) B.rS rot.zero i B.Γ B.Φ B.invP B.commute B.η motion
  let V:=c30rTod5OriginalFixedAlphaCoordinateRoom a B.Φ (-(-1:ℝ))
  have into:MapsTo Ψ U V:=fun _ hz=>(inv _ hz).1
  have projected:MapsTo Ψ U (chargedGaussianAngleProjection ⁻¹' a.target):=fun z hz=>(into hz).1
  have invD:ContDiffOn ℝ ∞ (fun z=>fderiv ℝ Ψi (Ψ z)) U:=(ψi.fderiv_of_isOpen Vo (by simp)).comp ψ into
  have zeroRaw:ContDiffOn ℝ ∞ (fun z=>raw 0 (Ψ z)) U:=
     rr.comp (contDiffOn_const.prodMk ψ) (fun z hz=>show ((0:ℝ),Ψ z)∈(univ:Set ℝ)×ˢ(chargedGaussianAngleProjection ⁻¹' a.target) from ⟨mem_univ _,projected hz⟩)
  have tS:ContDiffOn ℝ ∞ (T 0) U:=invD.clm_apply zeroRaw
  have aS:ContDiffOn ℝ ∞ axis U:=invD.clm_apply contDiffOn_const
  have identity(ε:ℝ):T ε=T 0+ε • axis:=by
    funext z
    have h:raw ε (Ψ z)-raw 0 (Ψ z)=(ε*σ) • eAxis 0:=split ε (Ψ z)
    rw [sub_eq_iff_eq_add] at h
    change fderiv ℝ Ψi (Ψ z) (raw ε (Ψ z))=fderiv ℝ Ψi (Ψ z) (raw 0 (Ψ z))+ε • fderiv ℝ Ψi (Ψ z) (σ • eAxis 0)
    rw [h,←smul_smul,map_add,map_smul];exact add_comm _ _
  refine ⟨Uo,tS,aS,identity,?_⟩
  intro K Kc KU n
  obtain ⟨c₀,c₀b⟩:=Kc.bddAbove_image ((ContinuousOn.continuousOn_iteratedFDeriv tS Uo (by simp : (n:ℕ∞ω)≤∞)).norm.mono KU)
  obtain ⟨c₁,c₁b⟩:=Kc.bddAbove_image ((ContinuousOn.continuousOn_iteratedFDeriv aS Uo (by simp : (n:ℕ∞ω)≤∞)).norm.mono KU)
  let C₀:=max 0 c₀
  let C₁:=max 0 c₁
  have C₀p:0≤C₀:=le_max_left _ _
  have C₁p:0≤C₁:=le_max_left _ _
  refine ⟨C₀+C₁,add_nonneg C₀p C₁p,?_⟩
  intro ε he z hz
  have ab:‖iteratedFDeriv ℝ n axis z‖≤C₁:=(c₁b (mem_image_of_mem _ hz)).trans (le_max_right _ _)
  have zb:‖iteratedFDeriv ℝ n (T 0) z‖≤C₀:=(c₀b (mem_image_of_mem _ hz)).trans (le_max_right _ _)
  have fr:ContDiffAt ℝ n axis z:=(aS.contDiffAt (Uo.mem_nhds (KU hz))).of_le (by simp)
  have zr:ContDiffAt ℝ n (T 0) z:=(tS.contDiffAt (Uo.mem_nhds (KU hz))).of_le (by simp)
  have sr:ContDiffAt ℝ n (ε • axis) z:=contDiffAt_const.smul fr
  have scaled:‖iteratedFDeriv ℝ n (ε • axis) z‖≤C₁*ε:=by
    rw [iteratedFDeriv_const_smul_apply fr,norm_smul,Real.norm_eq_abs,abs_of_nonneg he.1,mul_comm]
    exact mul_le_mul_of_nonneg_right ab he.1
  rw [identity,add_sub_cancel_left,iteratedFDeriv_add_apply zr sr]
  exact ⟨(norm_add_le _ _).trans (add_le_add zb (scaled.trans (mul_le_of_le_one_right C₁p he.2))),
      scaled.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left C₀p) he.1)⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_identical_original_Killing_field_in_its_fixed_alpha_extreme_coordinates_has_its_smooth_angular_limit_in_every_ambient_derivative
