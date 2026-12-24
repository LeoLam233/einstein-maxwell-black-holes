import TOD2_NORM_REAL_STATIONARY_DKILLING_SPLIT_R2
import TOD2_WEDGE_INWARD_ANCHOR_SEGMENT_R3
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The value and gradient of the actual one-sided null
sheet solve the Hessian-graph first-order system along
one inward-anchored line. This gives an ODE extension
route without invoking a general Whitney theorem. -/
namespace EMClassification
open Set Filter Function
open scoped Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 4300
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "X" => (E×ℝ)
local notation "J" => (ℝ×(X→L[ℝ]ℝ))

def normOriginalWedgeFirstJet (f : X→ℝ) (x : X) : J :=
  (f x,fderiv ℝ f x)

def normOriginalWedgeHessianGraphField
    (F : X→J→X→L[ℝ]X→L[ℝ]ℝ) (v : X) (x : X) (jet : J) : J :=
  (jet.2 v,F x jet v)

theorem norm_actual_wedge_first_jet_solves_hessian_graph_on_segment
    (a : E→ℝ) (S : Set E) (cs : Convex ℝ S) (top C : ℝ)
    (lip : ∀x∈S,∀y∈S,|a x-a y|≤C*‖x-y‖)
    (p q : X) (hp : p.1∈S) (hq : q∈originalWedgeEpigraph a S top)
    (pTop : p.2<top) (inward : C*‖p.1-q.1‖<p.2-q.2)
    (f : X→ℝ) (F : X→J→X→L[ℝ]X→L[ℝ]ℝ)
    (reg : ∀x∈originalWedgeEpigraph a S top,DifferentiableAt ℝ f x ∧
      DifferentiableAt ℝ (fderiv ℝ f) x)
    (hessian : ∀x∈originalWedgeEpigraph a S top,
      fderiv ℝ (fderiv ℝ f) x=F x (normOriginalWedgeFirstJet f x)) :
    let line := fun t:ℝ=>(1-t) • p+t • q
    ∀t∈Icc (0:ℝ) 1,HasDerivAt (normOriginalWedgeFirstJet f ∘ line)
      (normOriginalWedgeHessianGraphField F (q-p) (line t) (normOriginalWedgeFirstJet f (line t))) t := by
  intro line t ht
  have inside : line t∈originalWedgeEpigraph a S top :=
    original_wedge_inward_anchor_to_open_side_all_segment a S cs top C lip p q hp hq pTop inward t ht
  let V : ℝ→L[ℝ]X := ContinuousLinearMap.toSpanSingleton ℝ (q-p)
  have dl : HasDerivAt line (q-p) t := by
    have τ : HasFDerivAt (fun u:ℝ=>p+V u) V t := V.hasFDerivAt.const_add p
    have same : line=(fun u:ℝ=>p+V u) := by
      funext u
      change (1-u) • p+u • q=p+u • (q-p)
      rw [sub_smul,one_smul,smul_sub]
      abel
    rw [same]
    simpa [V] using τ.hasDerivAt
  have h := reg (line t) inside
  have value := h.1.hasFDerivAt.comp_hasDerivAt t dl
  have gradient : HasDerivAt ((fderiv ℝ f) ∘ line) (fderiv ℝ (fderiv ℝ f) (line t) (q-p)) t :=
    h.2.hasFDerivAt.comp_hasDerivAt t dl
  rw [hessian (line t) inside] at gradient
  exact value.prodMk gradient

end
end EMClassification
#print axioms EMClassification.norm_actual_wedge_first_jet_solves_hessian_graph_on_segment
