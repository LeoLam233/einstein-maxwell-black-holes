import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! The graph selected by the original exterior side, if continuous
and vanishing in the same continued gap, is the implicit graph. The
vertical derivative is the geometric derivative, not a new free slope. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
variable {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem original_wedge_selected_edge_is_smooth_of_actual_gap
    (d:Y×ℝ→ℝ) (p:Y) (a:Y→ℝ)
    (dC:ContDiffAt ℝ ∞ d (p,a p)) (aC:ContinuousAt a p)
    (root:∀ᶠ y in 𝓝 p,d (y,a y)=0)
    (transverse : fderiv ℝ d (p,a p) (0,1) ≠ 0) :
    ContDiffAt ℝ ∞ a p := by
  let q : Y×ℝ := (p,a p)
  let c : ℝ := fderiv ℝ d q (0,1)
  have c0 : c≠0 := transverse
  let L : ℝ→L[ℝ]ℝ := c • ContinuousLinearMap.id ℝ ℝ
  let J : ℝ→L[ℝ]ℝ := c⁻¹ • ContinuousLinearMap.id ℝ ℝ
  let E : ℝ≃L[ℝ]ℝ := ContinuousLinearEquiv.equivOfInverse L J
    (fun x=>by change c⁻¹*(c*x)=x;field_simp)
    (fun x=>by change c*(c⁻¹*x)=x;field_simp)
  have A : (fderiv ℝ d q).comp (ContinuousLinearMap.inr ℝ Y ℝ)=L := by
    apply ContinuousLinearMap.ext
    intro t
    change fderiv ℝ d q (0,t)=c*t
    rw [show ((0,t):Y×ℝ)= t • ((0,1):Y×ℝ) by simp, map_smul,smul_eq_mul]
    exact mul_comm _ _
  have inv : ((fderiv ℝ d q).comp (ContinuousLinearMap.inr ℝ Y ℝ)).IsInvertible := by
    rw [A]
    exact ⟨E,rfl⟩
  have reg : ContDiffAt ℝ ∞ d q := dC
  let B := reg.implicitFunction (by decide) inv
  have Bc : ContDiffAt ℝ ∞ B p := reg.contDiffAt_implicitFunction _ _
  have Eq : ∀ᶠ z in 𝓝 q, d z=d q ↔ B z.1=z.2 :=
    reg.eventually_apply_eq_iff_implicitFunction _ _
  have Z : d q=0 := root.self_of_nhds
  have u : ContinuousAt (fun y=>(y,a y)) p := continuousAt_id.prodMk aC
  have e := u.tendsto.eventually Eq
  exact Bc.congr_of_eventuallyEq (by
    filter_upwards [e,root] with y h hy
    exact (h.mp (hy.trans Z.symm)).symm)

theorem original_wedge_selected_edge_is_smooth_on_actual_strip
    (d:Y×ℝ→ℝ) (a:Y→ℝ) (U:Set Y) (Uo:IsOpen U)
    (dC:∀p∈U,ContDiffAt ℝ ∞ d (p,a p)) (aC:ContinuousOn a U)
    (root:∀p∈U,d (p,a p)=0)
    (transverse:∀p∈U,fderiv ℝ d (p,a p) (0,1)≠0) :
    ContDiffOn ℝ ∞ a U := by
  intro p hp
  have H : ∀ᶠ y in 𝓝 p,d (y,a y)=0 :=
    (show ∀ᶠ y in 𝓝 p,y∈U from Uo.mem_nhds hp).mono root
  exact (original_wedge_selected_edge_is_smooth_of_actual_gap d p a (dC p hp)
    ((aC p hp).continuousAt (Uo.mem_nhds hp)) H (transverse p hp)).contDiffWithinAt

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.original_wedge_selected_edge_is_smooth_of_actual_gap
#print axioms EMClassification.WedgeEdge.original_wedge_selected_edge_is_smooth_on_actual_strip
