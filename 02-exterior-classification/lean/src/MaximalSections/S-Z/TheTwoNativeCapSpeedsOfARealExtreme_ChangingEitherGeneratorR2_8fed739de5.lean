import C30RTod5OneActualTerminalAngularTensorAndBothGeneratedDriftsKeepEveryLiteralPhysicalFillingChartR3

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]

/-- The angular transport used on a physical cap is the original
joint flow, not a new convenient rotation of the same carrier.
In particular the two coefficients of an extreme cap are both
read on the same joint real phase. -/
structure C30RTod5ActualCommonCapAngularPhase (G:C30RTod5FixedNativePhysicalTerminalCapAngles C) where
    action:StationaryFlow C
    smooth:ContMDiff (RModel.prod PC) PC ∞ (fun p:ℝ×C=>action.eval p.1 p.2)
    ang:ℝ
    drift:ℝ
    angRead:∀y,G.Y y=ang • mfderiv RModel PC (fun s=>action.eval s y) 0 (1:ℝ)
    driftRead:∀y,G.W y=drift • mfderiv RModel PC (fun s=>action.eval s y) 0 (1:ℝ)

def C30RTod5ActualCommonCapAngularPhase.fromOneOriginalAction
    (G:C30RTod5FixedNativePhysicalTerminalCapAngles C)
    (P:StationaryFlow C)(ps:ContMDiff (RModel.prod PC) PC ∞ (fun p:ℝ×C=>P.eval p.1 p.2))
    (a:ℝ)(ay:∀y,G.Y y=a • mfderiv RModel PC (fun s=>P.eval s y) 0 (1:ℝ))(w:∀y,G.W y=0):
    C30RTod5ActualCommonCapAngularPhase G:=
  ⟨P,ps,a,0,ay,fun y=>(w y).trans (zero_smul _ _).symm⟩

theorem c30rTod5_the_two_actual_cap_drift_fields_of_a_charged_extreme_end_supply_one_joint_physical_angular_phase
    (G:C30RTod5FixedNativePhysicalTerminalCapAngles C)
    (P Q:ℝ→C→C)(σ:ℝ)
    (Y:∀y,G.Y y=σ • mfderiv RModel PC (fun s=>P s y) 0 (1:ℝ))
    (W:∀y,G.W y=σ • mfderiv RModel PC (fun s=>Q s y) 0 (1:ℝ))
    (same:(∀s y,P s y=y∧Q s y=y)∨
      ∃ (a b:ℝ)(Z:ℝ→C→C),
        (∀s t y,Z (s+t) y=Z s (Z t y))∧(∀y,Z 0 y=y)∧
        ContMDiff (RModel.prod PC) PC ∞ (fun p:ℝ×C=>Z p.1 p.2)∧
        ∀y,(mfderiv RModel PC (fun s=>P s y) 0 (1:ℝ):Ω)=a • mfderiv RModel PC (fun s=>Z s y) 0 (1:ℝ) ∧
        (mfderiv RModel PC (fun s=>Q s y) 0 (1:ℝ):Ω)=b • mfderiv RModel PC (fun s=>Z s y) 0 (1:ℝ)):
    Nonempty (C30RTod5ActualCommonCapAngularPhase G):=by
  rcases same with h|⟨a,b,Z,add,zero,sz,gen⟩
  · let φ:StationaryFlow C:=⟨fun _ y=>y,fun _=>rfl,fun _ _ _=>rfl⟩
    have d(f:ℝ→C)(y:C)(same:∀t,f t=y):mfderiv RModel PC f 0 (1:ℝ)=0:=by
      rw [show f=(fun _=>y) from funext same,mfderiv_const]
      rfl
    refine ⟨⟨φ,contMDiff_snd,0,0,?_,?_⟩⟩
    · intro y
      rw [Y,d _ y (fun t=>(h t y).1),smul_zero,zero_smul]
      rfl
    · intro y
      rw [W,d _ y (fun t=>(h t y).2),smul_zero,zero_smul]
      rfl
  · let φ:StationaryFlow C:=⟨Z,zero,add⟩
    refine ⟨⟨φ,sz,(σ*a),(σ*b),?_,?_⟩⟩
    · intro y
      rw [Y,(gen y).1]
      exact smul_smul σ a (mfderiv RModel PC (fun s=>Z s y) 0 (1:ℝ):Ω)
    · intro y
      rw [W,(gen y).2]
      exact smul_smul σ b (mfderiv RModel PC (fun s=>Z s y) 0 (1:ℝ):Ω)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_two_actual_cap_drift_fields_of_a_charged_extreme_end_supply_one_joint_physical_angular_phase
