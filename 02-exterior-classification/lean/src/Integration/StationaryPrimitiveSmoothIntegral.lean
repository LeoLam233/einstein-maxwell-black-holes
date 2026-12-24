import integration_tod3.StationaryPrimitiveIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Finite-order smoothness of a genuine compact-interval integral
in an open strip. A single extra derivative suffices for the base
step, which gives every finite order for smooth original fields.
This applies directly to the radial kernel of the Θ primitive. -/
namespace EMClassification.Tod3.StationaryPrimitive
open Filter MeasureTheory Set
open scoped Topology ContDiff Interval
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def spatialIntervalJet {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (F : E×ℝ→B) (p : E×ℝ) : E→L[ℝ] B :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)

theorem actual_contDiff_integral_derivative
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (F : E×ℝ→B) (U : Set E) (V : Set (E×ℝ))
    (hU : IsOpen U) (hV : IsOpen V) (hStrip : U×ˢ Icc 0 1 ⊆ V)
    (hF : ContDiffOn ℝ 1 F V) (x : E) (hx : x∈U) :
    HasFDerivAt (fun y=>∫ t in (0:ℝ)..1,F (y,t))
      (∫ t in (0:ℝ)..1,spatialIntervalJet F (x,t)) x := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU x hx
  let r := ε/2
  have hr : 0<r := half_pos hε
  have hBox : Metric.closedBall x r ×ˢ Icc (0:ℝ) 1 ⊆ V := by
    intro p hp
    exact hStrip ⟨hball (Metric.closedBall_subset_ball (half_lt_self hε) hp.1),hp.2⟩
  have hC : ContinuousOn (spatialIntervalJet F) V :=
    (hF.continuousOn_fderiv_of_isOpen hV le_rfl).clm_comp continuousOn_const
  refine actual_interval_derivative_compact_box
    (fun y t=>F (y,t)) (fun y t=>spatialIntervalJet F (y,t)) x r hr
      (hF.continuousOn.mono hBox) (hC.mono hBox) (fun y hy t ht=>?_ )
  have hyV : (y,t)∈V := hBox ⟨Metric.ball_subset_closedBall hy,ht⟩
  have hg : HasFDerivAt F (fderiv ℝ F (y,t)) (y,t) :=
    (((hF (y,t) hyV).contDiffAt (hV.mem_nhds hyV)).differentiableAt one_ne_zero).hasFDerivAt
  have hL : HasFDerivAt (fun z : E=>(z,t)) (ContinuousLinearMap.inl ℝ E ℝ) y :=
    (hasFDerivAt_id (𝕜:=ℝ) y).prodMk (hasFDerivAt_const (𝕜:=ℝ) t y)
  exact HasFDerivAt.comp (f:=fun z=>(z,t)) (g:=F) y hg hL

theorem actual_interval_integral_contDiffOn (n : ℕ) :
    ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
      (F : E×ℝ→B) (U : Set E) (V : Set (E×ℝ)),
      IsOpen U→IsOpen V→U×ˢ Icc 0 1⊆V→ContDiffOn ℝ ((n:ℕ∞ω)+1) F V→
      ContDiffOn ℝ (n:ℕ∞ω) (fun y=>∫ t in (0:ℝ)..1,F (y,t)) U := by
  induction n with
  | zero =>
    intro B _ _ F U V hU hV hStrip hF
    have h1 : ContDiffOn ℝ 1 F V := by simpa using hF
    have H : ContinuousOn (fun y=>∫ t in (0:ℝ)..1,F (y,t)) U := fun x hx=>
      (actual_contDiff_integral_derivative F U V hU hV hStrip h1 x hx).continuousAt.continuousWithinAt
    simpa only [Nat.cast_zero,contDiffOn_zero] using H
  | succ n ih =>
    intro B _ _ F U V hU hV hStrip hF
    have F1 : ContDiffOn ℝ 1 F V := hF.of_le (by simp)
    have Hd (x : E) (hx : x∈U) := actual_contDiff_integral_derivative F U V hU hV hStrip F1 x hx
    have Jreg : ContDiffOn ℝ ((n:ℕ∞ω)+1) (spatialIntervalJet F) V := by
      have H := hF.fderiv_of_isOpen (m:=(n:ℕ∞ω)+1) hV (by norm_num [Nat.cast_add])
      exact H.clm_comp contDiffOn_const
    have JI := ih (spatialIntervalJet F) U V hU hV hStrip Jreg
    have C : ContDiffOn ℝ ((n:ℕ∞ω)+1) (fun y=>∫ t in (0:ℝ)..1,F (y,t)) U := by
      apply (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr
      refine ⟨fun x hx=>(Hd x hx).differentiableAt.differentiableWithinAt,?_ ,?_⟩
      · simp
      · exact JI.congr (fun x hx=>(Hd x hx).fderiv)
    simpa only [Nat.cast_succ] using C

#print axioms actual_contDiff_integral_derivative
#print axioms actual_interval_integral_contDiffOn
end
end EMClassification.Tod3.StationaryPrimitive

