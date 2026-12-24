import TOD2_NORM_HEIGHT_PICARD_CONTINUITY_R3
import TOD2_NORM_TRUE_HEIGHT_AMPLITUDE_PROFILE_R4

/-! Select the actual fixed paths as a C² family once their
one-dimensional sourced vertical price is strict. The terminal
function is not a different unknown; it is literally the same
fixed path at time 1. -/
namespace EMClassification.RadialLiftIVP
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4350
set_option maxHeartbeats 2400000
local notation "X" => NormPlane

theorem norm_select_global_height_profile_and_root
    (F : HeightPhase→ℝ) (reg : ContDiff ℝ (1+1) F)
    (L M : X→HeightPath)
    (L₀ : ∀x t,0≤L x t)
    (small : ∀x,(∫s in (0:ℝ)..1,L x (ParallelIVP.clamp s))≤1/2)
    (difference : ∀(x:X) (t:Time) (a b:ℝ),‖F (t.val,(x,a))-F (t.val,(x,b))‖≤L x t*‖a-b‖)
    (vertical : ∀(x:X) (t:Time) (y:ℝ),‖fderiv ℝ F (t.val,(x,y)) (0,(0,1))‖≤L x t)
    (amplitude : ∀(x:X) (t:Time) (b:ℝ),‖F (t.val,(x,b))‖≤M x t) :
    ∃(P:X→HeightPath) (Y:X→ℝ→ℝ),ContDiff ℝ (1+1) P ∧
      (∀x,heightResidual F reg.continuous (x,P x)=0) ∧
      (∀(x:X) (t:Time), P x t=Y x t.val) ∧
      ContDiff ℝ (1+1) (fun x=>Y x 1) ∧
      ∀x,Y x 0=0 ∧ ∀t:Time,HasDerivAt (Y x) (F (t.val,(x,Y x t.val))) t.val ∧
        ‖Y x t.val‖≤∫s in (0:ℝ)..t.val,M x (ParallelIVP.clamp s) := by
  let G := heightPhysicalFamily F reg.continuous
  have H (x : X) : ContractingWith (1/2:NNReal) (picard (G x)) :=
    picard_contraction_integrated (G x) (L x) (L₀ x) (small x) (difference x)
  let Y := fun x=> (H x).fixedPoint (picard (G x))
  let Yext := fun x=>primitive (G x) (Y x)
  have fixed (x : X) : picard (G x) (Y x)=Y x := (H x).fixedPoint_isFixedPt
  have pv (x : X) (t : Time) : Y x t=Yext x t.val :=
    (congrArg (fun w:HeightPath=>w t) (fixed x)).symm
  have d (x : X) : ContDiffAt ℝ (1+1) Y x := by
    apply height_global_selected_receives_same_implicit F reg x Y
    · exact Eventually.of_forall H
    · exact Eventually.of_forall fixed
    let c := ((contDiff_succ_iff_fderiv.mp reg).2.2).continuous
    let a := heightVerticalSlope F c (x,Y x)
    let v := fun t:ℝ=>‖a (ParallelIVP.clamp t)‖
    let l := fun t:ℝ=>L x (ParallelIVP.clamp t)
    have vcont : Continuous v := (a.continuous.comp ParallelIVP.clamp_continuous).norm
    have lcont : Continuous l := (L x).continuous.comp ParallelIVP.clamp_continuous
    have price : (∫t in (0:ℝ)..1,v t)≤∫t in (0:ℝ)..1,l t := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
        (vcont.intervalIntegrable _ _) (lcont.intervalIntegrable _ _)
      intro t _
      change ‖fderiv ℝ F (heightLift (x,Y x) (ParallelIVP.clamp t)) (0,(0,1))‖≤L x (ParallelIVP.clamp t)
      rw [heightLift_apply]
      exact vertical x (ParallelIVP.clamp t) _
    exact (price.trans (small x)).trans_lt (by norm_num)
  refine ⟨Y,Yext,contDiff_iff_contDiffAt.mpr d,?_,pv,?_,fun x=>?_⟩
  · intro x
    have fx := fixed x
    unfold G at fx
    rw [height_picard_definitional_integral] at fx
    unfold heightResidual
    exact sub_eq_zero.mpr fx.symm
  · let v := (ContinuousMap.evalCLM ℝ (⟨(1:ℝ),by norm_num⟩:Time) : HeightPath→L[ℝ]ℝ)
    have val : (fun x=>Yext x 1)=(fun x=>v (Y x)) :=
      funext (fun x=>(pv x ⟨(1:ℝ),by norm_num⟩).symm)
    rw [val]
    exact v.contDiff.comp (contDiff_iff_contDiffAt.mpr d)
  · refine ⟨by simp [Yext,primitive],fun t=>?_⟩
    have f := primitive_derivative (G x) (Y x) t.val
    have U : integrand (G x) (Y x) t.val=F (t.val,(x,Yext x t.val)) := by
      unfold integrand
      rw [ParallelIVP.clamp_eq,pv x t]
      rfl
    rw [U] at f
    refine ⟨f,?_⟩
    exact intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) t.2.1
      (Eventually.of_forall (fun s _=>amplitude x (ParallelIVP.clamp s) (Y x (ParallelIVP.clamp s))))
      (((M x).continuous.comp ParallelIVP.clamp_continuous).intervalIntegrable _ _)

end
end EMClassification.RadialLiftIVP
#print axioms EMClassification.RadialLiftIVP.norm_select_global_height_profile_and_root

