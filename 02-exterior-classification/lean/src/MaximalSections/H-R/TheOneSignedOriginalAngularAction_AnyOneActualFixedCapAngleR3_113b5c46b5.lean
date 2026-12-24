import C30RTod5TheSameFixedOrdinaryPositiveCapSuppliesItsExactGenuineAngularGramAndPhysicalTimeDerivativeForEachOriginalSwitchRoomR6

namespace EMClassification.Tod4
open Set Filter Function Topology Metric TopologicalSpace ContinuousLinearMap C30RSeatEnds
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]

/-- The exact original signed time leg in a cap receiving chart.
In particular a degenerate end and its positive-gravity counterpart
use the same derivative rule, including the original time sign. -/
theorem c30rTod5_the_actual_original_signed_angle_action_pays_its_exact_physical_time_leg_in_its_own_receiving_chart
    (X:C30RTod5FixedNativePhysicalTerminalCapAngles C)
    (P:StationaryFlow C)(σ:ℝ)
    (ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P.eval z.1 z.2))
    (xY:∀y,X.Y y=σ • mfderiv RModel PC (fun t:ℝ=>P.eval t y) 0 (1:ℝ))
    (e:OpenPartialHomeomorph C Ω)
    (es:ContMDiffOn PC PC ∞ e e.source)(ei:ContMDiffOn PC PC ∞ e.symm e.target):
    ∀β∈e.target,
      let move(t:ℝ×Ω):Ω:=e (P.eval (σ*t.1) (e.symm t.2))
      HasFDerivAt move (fderiv ℝ move (0,β)) (0,β) ∧
        fderiv ℝ move (0,β) (1,0)=mfderiv PC PC e (e.symm β) (X.Y (e.symm β)):=by
  classical
  intro β Hb move
  let y:=e.symm β
  let P'(t:ℝ)(z:C):C:=P.eval (σ*t) z
  have zero':∀x,P' 0 x=x:=by intro x;change P.eval (σ*0) x=x;rw [mul_zero,P.zero]
  have ps':ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P' z.1 z.2):=
    ps.comp (((contMDiff_const:ContMDiff (RModel.prod PC) RModel ∞ (fun _ : ℝ×C=>σ)).mul
      contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨md,leg,_⟩:=c30rTod5_the_actual_cap_angles_differentiate_the_true_stationary_action_with_exactly_the_original_time_column
    P' zero' ps' e es ei β Hb
  refine ⟨md,leg.trans ?_⟩
  have time:HasDerivAt (fun t:ℝ=>σ*t) σ 0:=by
    simpa only [id_eq,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul σ
  have py:MDifferentiableAt RModel PC (fun t:ℝ=>P.eval t y) ((fun t:ℝ=>σ*t) 0):=by
    change MDifferentiableAt RModel PC (fun t:ℝ=>P.eval t y) (σ*0)
    rw [mul_zero]
    exact (ps.comp (contMDiff_id.prodMk (contMDiff_const (c:=y)))).contMDiffAt.mdifferentiableAt (by simp)
  have pD:mfderiv RModel PC (fun t:ℝ=>P' t y) 0 (1:ℝ)=
      σ • mfderiv RModel PC (fun t:ℝ=>P.eval t y) 0 (1:ℝ):=by
    have hcomp:=mfderiv_comp_apply (I:=RModel) (I':=RModel) (I'':=PC) 0 py time.differentiableAt.mdifferentiableAt (1:ℝ)
    have dt:(mfderiv RModel RModel (fun t:ℝ=>σ*t) 0 (1:ℝ):ℝ)=σ:=by
      rw [mfderiv_eq_fderiv,time.hasFDerivAt.fderiv]
      exact one_smul ℝ σ
    change (mfderiv RModel PC (fun t:ℝ=>P' t y) 0 (1:ℝ):Ω) =
      (mfderiv RModel PC (fun t:ℝ=>P.eval t y) (σ*0)
        ((mfderiv RModel RModel (fun t:ℝ=>σ*t) 0 (1:ℝ)):ℝ):Ω) at hcomp
    have hop : (mfderiv RModel PC (fun t:ℝ=>P.eval t y) (σ*0)
        ((mfderiv RModel RModel (fun t:ℝ=>σ*t) 0 (1:ℝ)):ℝ):Ω)=
        (mfderiv RModel PC (fun t:ℝ=>P.eval t y) 0 σ:Ω):=by
      rw [dt,mul_zero]
    have sm : (mfderiv RModel PC (fun t:ℝ=>P.eval t y) 0 σ:Ω)=
        σ • (mfderiv RModel PC (fun t:ℝ=>P.eval t y) 0 (1:ℝ):Ω):=by
      let A : ℝ→L[ℝ]Ω:=mfderiv RModel PC (fun t:ℝ=>P.eval t y) 0
      change A σ=σ • A 1
      have one : σ=σ • (1:ℝ):=by change σ=σ*1;exact (mul_one σ).symm
      exact (congrArg (fun s:ℝ=>A s) one).trans (A.map_smul σ (1:ℝ))
    exact hcomp.trans (hop.trans sm)
  change mfderiv PC PC e y (mfderiv RModel PC (fun t:ℝ=>P' t y) 0 (1:ℝ))=mfderiv PC PC e y (X.Y y)
  rw [pD,xY]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_original_signed_angle_action_pays_its_exact_physical_time_leg_in_its_own_receiving_chart
