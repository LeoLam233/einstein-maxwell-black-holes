import C30RTod5TheTwoNativeCapSpeedsOfARealExtremeEndUseTheirSingleActualAngularPhaseWithoutChangingEitherGeneratorR2
import C30RTod5TheSameActualExtremeClockReadsTheWholeSignedSwitchSpacetimeThroughItsLiteralOriginalScaledCorotatingWriterR2

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open C30RSeatEnds Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]

/-- The same phase which installs both angular columns also gives
an equality of the true actions, including the zero-action branch.
In particular replacing the source equivalence by equality of
the two infinitesimal speeds would be insufficient for this step. -/
theorem c30rTod5_the_same_joint_original_extreme_cap_phase_has_literal_stationary_cancellation_and_true_radial_corotation
    (X:C30RTod5FixedNativePhysicalTerminalCapAngles C)
    (P:StationaryFlow C)(Φ:C×ℝ→C)(σ:ℝ)
    (rY:∀y,X.Y y=σ • mfderiv RModel PC (fun s=>P.eval s y) 0 (1:ℝ))
    (rW:∀y,X.W y=σ • mfderiv RModel PC (fun s=>Φ (y,s)) 0 (1:ℝ))
    (same:(∀s y,P.eval s y=y∧Φ (y,s)=y)∨
      ∃ (a b:ℝ)(Z:ℝ→C→C),
      (∀s t y,Z (s+t) y=Z s (Z t y)) ∧ (∀y,Z 0 y=y) ∧
      ContMDiff (RModel.prod PC) PC ∞ (fun p:ℝ×C=>Z p.1 p.2) ∧
      (∀t y,P.eval t y=Z (a*t) y ∧ Φ (y,t)=Z (b*t) y) ∧
      ∀y,(mfderiv RModel PC (fun s=>P.eval s y) 0 (1:ℝ):Ω)=a • mfderiv RModel PC (fun s=>Z s y) 0 (1:ℝ) ∧
        (mfderiv RModel PC (fun s=>Φ (y,s)) 0 (1:ℝ):Ω)=b • mfderiv RModel PC (fun s=>Z s y) 0 (1:ℝ)):
    ∃ F:C30RTod5ActualCommonCapAngularPhase X,
      ∀r t y,P.eval (σ*t) (F.action.eval (-(F.ang+r*F.drift)*t) y)=Φ (y,-(σ*r)*t):=by
  rcases same with h|⟨a,b,Z,add,zero,sz,action,gen⟩
  · let F:StationaryFlow C:=⟨fun _ y=>y,fun _=>rfl,fun _ _ _=>rfl⟩
    have df(f:ℝ→C)(y:C)(same:∀t,f t=y):mfderiv RModel PC f 0 (1:ℝ)=0:=by
      rw [show f=(fun _=>y) from funext same,mfderiv_const]
      rfl
    refine ⟨⟨F,contMDiff_snd,0,0,?_,?_⟩,?_⟩
    · intro y
      rw [rY,df _ y (fun s=>(h s y).1),smul_zero,zero_smul] <;> rfl
    · intro y
      rw [rW,df _ y (fun s=>(h s y).2),smul_zero,zero_smul] <;> rfl
    · intro r t y
      exact ((h (σ*t) y).1).trans (h (-(σ*r)*t) y).2.symm
  · let F:StationaryFlow C:=⟨Z,zero,add⟩
    refine ⟨⟨F,sz,σ*a,σ*b,?_,?_⟩,?_⟩
    · intro y
      rw [rY,(gen y).1]
      exact smul_smul σ a (mfderiv RModel PC (fun s=>Z s y) 0 (1:ℝ):Ω)
    · intro y
      rw [rW,(gen y).2]
      exact smul_smul σ b (mfderiv RModel PC (fun s=>Z s y) 0 (1:ℝ):Ω)
    · intro r t y
      change P.eval (σ*t) (Z (-(σ*a+r*(σ*b))*t) y)=Φ (y,-(σ*r)*t)
      rw [(action _ _).1,←add,(action _ y).2]
      congr 2
      ring

variable {M U:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U][ChartedSpace SpaceModel U][IsManifold STModel ∞ M][IsManifold CutModel ∞ U]
  {H:ClassificationInput (M:=M) (S:=U)}{τ:ℝ}

/-- On the true unchanged cylinder the time-one path now has the
actual original corotating label. The observer clock stays the
given stationary product clock at every real time. -/
theorem c30rTod5_the_old_extreme_band_with_its_same_signed_cap_speeds_writes_the_true_corotating_path_in_the_original_stationary_product
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    (e:OpenPartialHomeomorph (C30RBase H) (ℝ×C))
    (E:ℝ→ℝ→C→M)(σ l η:ℝ)(P:StationaryFlow C)(Φ:C×ℝ→C)
    (X:C30RTod5FixedNativePhysicalTerminalCapAngles C)(F:C30RTod5ActualCommonCapAngularPhase X)
    (motion:∀r∈Ioo (0:ℝ) η,∀t y,H.flow.eval t (E r 0 y)=E r (σ*t) (P.eval (σ*t) y))
    (zero:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=E (Real.exp (-s)) 0 y)
    (cancel:∀r t y,P.eval (σ*t) (F.action.eval (-(F.ang+r*F.drift)*t) y)=Φ (y,-(σ*r)*t)):
    ∀r∈Ioo (0:ℝ) η,l< -Real.log r → ∀t y,
      (N.product (t,e.symm (-Real.log r,F.action.eval (-(F.ang+r*F.drift)*t) y))).val=
      E r (σ*t) (Φ (y,-(σ*r)*t)):=by
  intro r rp rl t y
  have base:=zero (-Real.log r) rl (F.action.eval (-(F.ang+r*F.drift)*t) y)
  rw [neg_neg,Real.exp_log rp.1] at base
  rw [N.flow,base,motion r rp,cancel]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_joint_original_extreme_cap_phase_has_literal_stationary_cancellation_and_true_radial_corotation
#print axioms EMClassification.Tod4.c30rTod5_the_old_extreme_band_with_its_same_signed_cap_speeds_writes_the_true_corotating_path_in_the_original_stationary_product
