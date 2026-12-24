import TOD2_WEDGE_ACTUAL_CLOSED_FIRST_JET_EQUATION_R3
import TOD2_WEDGE_ORIGINAL_EDGE_SMOOTH_IMPLICIT_GAP_R2

namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
variable {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
local notation "X" => (Y×ℝ)
local notation "J" => (ℝ×(X→L[ℝ]ℝ))

omit [CompleteSpace Y] in
theorem original_wedge_continued_jet_value_is_actual_at_lip
    (A:Set X) (x:X) (xA:x∈closure A) (u:X→J) (f:X→ℝ)
    (uC:ContinuousAt u x) (fC:ContinuousAt f x) (E:∀y∈A,(u y).1=f y) :
    (u x).1=f x := by
  let _ : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp xA
  exact tendsto_nhds_unique_of_eventuallyEq uC.fst.continuousWithinAt fC.continuousWithinAt
    ((show ∀ᶠ y in 𝓝[A] x,y∈A from self_mem_nhdsWithin).mono E)

omit [CompleteSpace Y] in
theorem original_wedge_lip_gap_value_and_vertical_derivative
    (p:Y) (a:Y→ℝ) (O A:Set X) (Oo:IsOpen O) (Ao:IsOpen A)
    (u v:X→J) (f g:X→ℝ) (F G:X×J→X→L[ℝ]X→L[ℝ]ℝ)
    (uC:ContDiffOn ℝ ∞ u O) (vC:ContDiffOn ℝ ∞ v O)
    (FC:Continuous F) (GC:Continuous G)
    (Fagree:∀x∈A,u x=normOriginalWedgeFirstJet f x)
    (Gagree:∀x∈A,v x=normOriginalWedgeFirstJet g x)
    (Fdiff:∀x∈A,DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (fderiv ℝ f) x)
    (Gdiff:∀x∈A,DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ (fderiv ℝ g) x)
    (Fh:∀x∈A,fderiv ℝ (fderiv ℝ f) x=F (x,normOriginalWedgeFirstJet f x))
    (Gh:∀x∈A,fderiv ℝ (fderiv ℝ g) x=G (x,normOriginalWedgeFirstJet g x))
    (xA:(p,a p)∈closure A) (xO:(p,a p)∈O)
    (fC:ContinuousAt f (p,a p)) (gC:ContinuousAt g (p,a p))
    (trace:f (p,a p)=g (p,a p)) :
    (u (p,a p)).1=(v (p,a p)).1 ∧
      fderiv ℝ (fun x=>(u x).1-(v x).1) (p,a p) (0,1)=
      (u (p,a p)).2 (0,1)-(v (p,a p)).2 (0,1) := by
  let x : X := (p,a p)
  have l := (uC x xO).contDiffAt (Oo.mem_nhds xO)
  have r := (vC x xO).contDiffAt (Oo.mem_nhds xO)
  have E₁ := original_wedge_continued_jet_value_is_actual_at_lip A x xA u f
    l.continuousAt fC (fun y hy=>congrArg Prod.fst (Fagree y hy))
  have E₂ := original_wedge_continued_jet_value_is_actual_at_lip A x xA v g
    r.continuousAt gC (fun y hy=>congrArg Prod.fst (Gagree y hy))
  have H₁ := norm_actual_closed_wedge_first_jet_equation u f F O A Oo Ao
    (uC.of_le (by decide)) FC Fagree Fdiff Fh x xA xO
  have H₂ := norm_actual_closed_wedge_first_jet_equation v g G O A Oo Ao
    (vC.of_le (by decide)) GC Gagree Gdiff Gh x xA xO
  have d₁ := ((l.differentiableAt (by simp)).hasFDerivAt).fst
  have d₂ := ((r.differentiableAt (by simp)).hasFDerivAt).fst
  refine ⟨E₁.trans (trace.trans E₂.symm),?_⟩
  change fderiv ℝ ((fun y=>(u y).1)-(fun y=>(v y).1)) x (0,1)=_
  rw [(d₁.sub d₂).fderiv,H₁,H₂]
  rfl

end
end EMClassification
#print axioms EMClassification.original_wedge_continued_jet_value_is_actual_at_lip
#print axioms EMClassification.original_wedge_lip_gap_value_and_vertical_derivative
