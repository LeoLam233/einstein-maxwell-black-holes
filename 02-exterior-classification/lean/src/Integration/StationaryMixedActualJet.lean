import EINSTEIN_MAXWELL
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The spatial and angle derivatives of the *same actual* scalar
coefficient family commute. This supports the Christoffel space
jet entering production Ricci, not an independent mixed-jet axiom. -/
namespace EMClassification.Tod3.StationaryRicci
open Filter Set
open scoped Topology ContDiff
noncomputable section

def angleTimeSlot (F : ℝ×SpaceTimeModel→ℝ) (t : ℝ) (x : SpaceTimeModel) : ℝ :=
  deriv (fun s=>F (s,x)) t

def angleSpaceSlot (F : ℝ×SpaceTimeModel→ℝ) (t : ℝ) (x u : SpaceTimeModel) : ℝ :=
  fderiv ℝ (fun y=>F (t,y)) x u

theorem actual_angle_space_slice (F : ℝ×SpaceTimeModel→ℝ) (t : ℝ) (x u : SpaceTimeModel)
    (hF : DifferentiableAt ℝ F (t,x)) :
    angleSpaceSlot F t x u=fderiv ℝ F (t,x) (0,u) := by
  have hL := (hasFDerivAt_const (𝕜:=ℝ) t x).prodMk (hasFDerivAt_id (𝕜:=ℝ) x)
  have H := HasFDerivAt.comp (f:=fun y=>(t,y)) (g:=F) x hF.hasFDerivAt hL
  change HasFDerivAt (fun y=>F (t,y)) _ x at H
  unfold angleSpaceSlot
  rw [H.fderiv]
  simp

theorem actual_angle_time_slice (F : ℝ×SpaceTimeModel→ℝ) (t : ℝ) (x : SpaceTimeModel)
    (hF : DifferentiableAt ℝ F (t,x)) :
    angleTimeSlot F t x=fderiv ℝ F (t,x) (1,0) := by
  have hL := (hasFDerivAt_id (𝕜:=ℝ) t).prodMk (hasFDerivAt_const (𝕜:=ℝ) x t)
  have H := (HasFDerivAt.comp (f:=fun s=>(s,x)) (g:=F) t hF.hasFDerivAt hL).hasDerivAt
  change HasDerivAt (fun s=>F (s,x)) _ t at H
  unfold angleTimeSlot
  rw [H.deriv]
  simp

theorem actual_mixed_joint_jets (F : ℝ×SpaceTimeModel→ℝ) (θ : ℝ) (x u : SpaceTimeModel)
    (hF : ContDiffAt ℝ 2 F (θ,x)) :
    HasDerivAt (fun t=>fderiv ℝ F (t,x) (0,u))
      (fderiv ℝ (fun y=>fderiv ℝ F (θ,y) (1,0)) x u) θ := by
  let E := SpaceTimeModel
  let a : ℝ×E := (1,0)
  let b : ℝ×E := (0,u)
  let J := fderiv ℝ (fderiv ℝ F) (θ,x)
  have hC : ContDiffAt ℝ 1 (fderiv ℝ F) (θ,x) := hF.fderiv_right (m:=1) (by decide)
  have hD := hC.differentiableAt one_ne_zero
  have he (v : ℝ×E) : HasFDerivAt (fun p=>fderiv ℝ F p v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp J) (θ,x) :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp _ hD.hasFDerivAt
  have hθ := (hasFDerivAt_id (𝕜:=ℝ) θ).prodMk (hasFDerivAt_const (𝕜:=ℝ) x θ)
  have hx := (hasFDerivAt_const (𝕜:=ℝ) θ x).prodMk (hasFDerivAt_id (𝕜:=ℝ) x)
  have ht : HasDerivAt (fun t=>fderiv ℝ F (t,x) (0,u)) (J a b) θ :=
    (HasFDerivAt.comp (f:=fun t=>(t,x)) (g:=fun p=>fderiv ℝ F p b) θ (he b) hθ).hasDerivAt
  have hsp : fderiv ℝ (fun y=>fderiv ℝ F (θ,y) (1,0)) x u=J b a :=
    congrArg (fun D : E→L[ℝ] ℝ=>D u) ((he a).comp x hx).fderiv
  have hsym : J a b=J b a := (hF.isSymmSndFDerivAt (by simp)) a b
  rwa [hsp,←hsym]

theorem actual_mixed_chart_angle_derivative (F : ℝ×SpaceTimeModel→ℝ)
    (θ : ℝ) (x : SpaceTimeModel) (d : Ix4) (hF : ContDiffAt ℝ 2 F (θ,x)) :
    HasDerivAt (fun t=>chartPartial (fun y=>F (t,y)) x d)
      (chartPartial (angleTimeSlot F θ) x d) θ := by
  obtain ⟨U,hU,hFu⟩ := hF.contDiffOn (m:=2) le_rfl (by simp)
  obtain ⟨W,hWU,openW,hWx⟩ := mem_nhds_iff.mp hU
  have reg (p : ℝ×SpaceTimeModel) (hp : p∈W) : DifferentiableAt ℝ F p :=
    ((hFu p (hWU hp)).contDiffAt (mem_of_superset (openW.mem_nhds hp) hWU)).differentiableAt
      (by decide)
  have htime : ContinuousAt (fun t : ℝ=>(t,x)) θ :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hspace : ContinuousAt (fun y : SpaceTimeModel=>(θ,y)) x :=
    (continuous_const.prodMk continuous_id).continuousAt
  have Eθ : (fun t=>angleSpaceSlot F t x (eAxis d)) =ᶠ[𝓝 θ] (fun t=>fderiv ℝ F (t,x) (0,eAxis d)) :=
    (htime.eventually (openW.mem_nhds hWx)).mono
      (fun t ht=>actual_angle_space_slice F t x (eAxis d) (reg (t,x) ht))
  have Ex : angleTimeSlot F θ =ᶠ[𝓝 x] (fun y=>fderiv ℝ F (θ,y) (1,0)) :=
    (hspace.eventually (openW.mem_nhds hWx)).mono
      (fun y hy=>actual_angle_time_slice F θ y (reg (θ,y) hy))
  change HasDerivAt (fun t=>angleSpaceSlot F t x (eAxis d)) (fderiv ℝ (angleTimeSlot F θ) x (eAxis d)) θ
  rw [Ex.fderiv_eq]
  exact (actual_mixed_joint_jets F θ x (eAxis d) hF).congr_of_eventuallyEq Eθ

#print axioms actual_angle_space_slice
#print axioms actual_angle_time_slice
#print axioms actual_mixed_chart_angle_derivative
end
end EMClassification.Tod3.StationaryRicci

