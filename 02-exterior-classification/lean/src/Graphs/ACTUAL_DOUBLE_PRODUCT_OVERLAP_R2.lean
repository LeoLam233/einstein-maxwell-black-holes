import TOD4_GRAPH_ACTUAL_DOUBLE_SIGNED_COLLAR_R6
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The actual double has smooth product transitions on a genuine
terminal collar. This uses the same radial defining coordinate and
the same angular labels, rather than differentiating the absolute
value in a chart transition through the join. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology ContDiff
noncomputable section

variable {B E : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem actualFillingDouble_same_product_overlap
    (d : B→ℝ) (d₀ : ∀ x,0≤d x)
    (e f : OpenPartialHomeomorph B (Set.Ici (0:ℝ)×E))
    (re : ∀ x∈e.source,(e x).1.val=d x)
    (rf : ∀ x∈f.source,(f x).1.val=d x)
    (φ : E→E)
    (ang : ∀ x∈e.source∩f.source,(f x).2=φ (e x).2) :
    let U := actualFillingDouble_signed_collar d d₀ e re
    let V := actualFillingDouble_signed_collar d d₀ f rf
    EqOn (V∘U.symm) (fun y=>(y.1,φ y.2))
      {y | y∈U.target ∧ U.symm y∈V.source} := by
  intro U V y hy
  let b := U.symm y
  have Uval : U b=y := U.right_inv hy.1
  have eIn : b.val.2∈e.source := U.map_target hy.1
  have fIn : b.val.2∈f.source := hy.2
  have ex : (U b).1=b.val.1 := rfl
  have ey : (U b).2=(e b.val.2).2 := rfl
  have fx : (V b).1=b.val.1 := rfl
  have fy : (V b).2=(f b.val.2).2 := rfl
  change V b=(y.1,φ y.2)
  apply Prod.ext
  · rw [fx,←ex,Uval]
  · rw [fy,ang _ ⟨eIn,fIn⟩,←ey,Uval]

theorem actualFillingDouble_same_product_overlap_smooth
    (d : B→ℝ) (d₀ : ∀ x,0≤d x)
    (e f : OpenPartialHomeomorph B (Set.Ici (0:ℝ)×E))
    (re : ∀ x∈e.source,(e x).1.val=d x)
    (rf : ∀ x∈f.source,(f x).1.val=d x)
    (φ : E→E) (W : Set E) (p : ContDiffOn ℝ ∞ φ W)
    (ang : ∀ x∈e.source∩f.source,(f x).2=φ (e x).2)
    (inW : ∀ x∈e.source∩f.source,(e x).2∈W) :
    let U := actualFillingDouble_signed_collar d d₀ e re
    let V := actualFillingDouble_signed_collar d d₀ f rf
    ContDiffOn ℝ ∞ (V∘U.symm) {y | y∈U.target ∧ U.symm y∈V.source} := by
  intro U V
  let O : Set (ℝ×E) := {y | y∈U.target ∧ U.symm y∈V.source}
  have hto (y : ℝ×E) (hy : y∈O) : y.2∈W := by
    have k (b : ActualFillingDouble d) : (U b).2=(e b.val.2).2 := rfl
    have Y := congrArg Prod.snd (U.right_inv hy.1)
    rw [k] at Y
    rw [←Y]
    exact inW _ ⟨U.map_target hy.1,hy.2⟩
  have P : ContDiffOn ℝ ∞ (fun y : ℝ×E=>(y.1,φ y.2)) O :=
    contDiff_fst.contDiffOn.prodMk (p.comp contDiff_snd.contDiffOn hto)
  exact P.congr (actualFillingDouble_same_product_overlap d d₀ e f re rf φ ang)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFillingDouble_same_product_overlap
#print axioms EMClassification.Tod4.actualFillingDouble_same_product_overlap_smooth
