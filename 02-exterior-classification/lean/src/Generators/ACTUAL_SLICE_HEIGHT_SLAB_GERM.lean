import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Filter
open scoped Topology ContDiff
namespace EMClassification

/-- A local chart of the exact physical slice in a true tube after
    solving for height. The equality is restricted to the local slab. -/
structure HorizonActualSliceHeightGerm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Set (E × ℝ)) (p : E × ℝ) where
  U : Set E
  J : Set ℝ
  h : E → ℝ
  open_U : IsOpen U
  open_J : IsOpen J
  mem_U : p.1 ∈ U
  mem_J : p.2 ∈ J
  hC : ContDiffOn ℝ 2 h U
  read : ∀ y ∈ U, ∀ r ∈ J, (y,r) ∈ A ↔ r = h y

namespace HorizonActualSliceHeightGerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Set (E × ℝ)} {p q : E × ℝ}

/-- If two real graph slabs enclose the same slice point, the germs
    agree even though their slab widths and witness graphs differ. -/
theorem same_height_germ_at_common_point (F : HorizonActualSliceHeightGerm A p)
    (G : HorizonActualSliceHeightGerm A q)
    (hq : q ∈ A) (hU : q.1 ∈ F.U) (hJ : q.2 ∈ F.J) :
    F.h =ᶠ[𝓝 q.1] G.h := by
  have hqF : q.2 = F.h q.1 := (F.read q.1 hU q.2 hJ).mp hq
  have hFcont : ContinuousAt F.h q.1 :=
    (F.hC.continuousOn q.1 hU).continuousAt (F.open_U.mem_nhds hU)
  have hF₁ : ∀ᶠ y in 𝓝 q.1, F.h y ∈ F.J :=
    hFcont.tendsto (F.open_J.mem_nhds (hqF ▸ hJ))
  have hF₂ : ∀ᶠ y in 𝓝 q.1, F.h y ∈ G.J :=
    hFcont.tendsto (G.open_J.mem_nhds (hqF ▸ G.mem_J))
  filter_upwards [F.open_U.mem_nhds hU,G.open_U.mem_nhds G.mem_U,hF₁,hF₂]
    with y hyF hyG hy₁ hy₂
  exact (G.read y hyG (F.h y) hy₂).mp ((F.read y hyF (F.h y) hy₁).mpr rfl)

theorem same_height_fderiv_at_common_point (F : HorizonActualSliceHeightGerm A p)
    (G : HorizonActualSliceHeightGerm A q)
    (hq : q ∈ A) (hU : q.1 ∈ F.U) (hJ : q.2 ∈ F.J) :
    fderiv ℝ F.h q.1 = fderiv ℝ G.h q.1 :=
  (F.same_height_germ_at_common_point G hq hU hJ).fderiv_eq

end HorizonActualSliceHeightGerm
end EMClassification
#print axioms EMClassification.HorizonActualSliceHeightGerm.same_height_germ_at_common_point
#print axioms EMClassification.HorizonActualSliceHeightGerm.same_height_fderiv_at_common_point