import TOD2_WEDGE_TRUE_EPIGRAPH_PATH_R2
import Mathlib.Analysis.Calculus.MeanValue

/-! Feed the original within-one-side polygon to the genuine
first jet. No segment is taken across the other exterior
side. The resulting geometric constant stays uniform while
the two points approach the actual edge. -/
namespace EMClassification
open Set Function Filter
open scoped Topology
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 2150000

theorem original_wedge_actual_polygon_first_jet_price
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E→ℝ) (S : Set E) (cs : Convex ℝ S) (H C K : ℝ) (hC : 0≤C) (hK : 0≤K)
    (lip : ∀u∈S,∀v∈S,|a u-a v|≤C*‖u-v‖)
    (h : (E×ℝ)→ℝ)
    (reg : ∀z∈originalWedgeEpigraph a S H,DifferentiableAt ℝ (fderiv ℝ h) z)
    (price : ∀z∈originalWedgeEpigraph a S H,‖fderiv ℝ (fderiv ℝ h) z‖≤K)
    (x y : E×ℝ) (hx : x∈originalWedgeEpigraph a S H)
    (hy : y∈originalWedgeEpigraph a S H)
    (buffer : max x.2 y.2+C*‖y.1-x.1‖<H) :
    ‖fderiv ℝ h x-fderiv ℝ h y‖≤K*(2*C+2)*‖x-y‖ := by
  obtain ⟨p,q,X,Y,Z,size⟩ := original_wedge_actual_epigraph_polygon a S cs H C hC lip x y hx hy buffer
  let f := fderiv ℝ h
  have one (u v : E×ℝ) (U : segment ℝ u v⊆originalWedgeEpigraph a S H) :
      ‖f u-f v‖≤K*‖u-v‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (f:=f) (fun z hz=>reg z (U hz))
      (fun z hz=>price z (U hz)) (convex_segment u v) (right_mem_segment ℝ u v) (left_mem_segment ℝ u v)
  have S₁ := one x p X
  have S₂ := one p q Y
  have S₃ := one q y Z
  have T : ‖f x-f y‖≤‖f x-f p‖+‖f p-f q‖+‖f q-f y‖ := by
    rw [show f x-f y=(f x-f p)+(f p-f q)+(f q-f y) by abel]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine (T.trans (add_le_add (add_le_add S₁ S₂) S₃)).trans ?_
  have Q := mul_le_mul_of_nonneg_left size hK
  calc
    _=K*(‖x-p‖+‖p-q‖+‖q-y‖) := by ring
    _≤K*((2*C+2)*‖x-y‖) := Q
    _=_ := by ring

theorem original_wedge_actual_first_jet_buffered_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E→ℝ) (S : Set E) (cs : Convex ℝ S) (H C K : ℝ) (hC : 0≤C) (hK : 0≤K)
    (lip : ∀u∈S,∀v∈S,|a u-a v|≤C*‖u-v‖)
    (h : (E×ℝ)→ℝ)
    (reg : ∀z∈originalWedgeEpigraph a S H,DifferentiableAt ℝ (fderiv ℝ h) z)
    (price : ∀z∈originalWedgeEpigraph a S H,‖fderiv ℝ (fderiv ℝ h) z‖≤K)
    (c : E) (ρ b : ℝ) (buffer : b+2*C*ρ<H) :
    LipschitzOnWith ⟨K*(2*C+2),mul_nonneg hK (by linarith only [hC])⟩ (fderiv ℝ h)
      (originalWedgeEpigraph a S H ∩ {z| ‖z.1-c‖<ρ ∧ z.2<b}) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  rw [dist_eq_norm,dist_eq_norm]
  have sep : ‖y.1-x.1‖≤2*ρ := by
    calc
      _=‖(y.1-c)+(c-x.1)‖ := by congr 1;abel
      _≤‖y.1-c‖+‖c-x.1‖ := norm_add_le _ _
      _≤2*ρ := by rw [norm_sub_rev c x.1];linarith only [hx.2.1,hy.2.1]
  have top : max x.2 y.2≤b := max_le hx.2.2.le hy.2.2.le
  have bfy : max x.2 y.2+C*‖y.1-x.1‖<H := by
    have t := mul_le_mul_of_nonneg_left sep hC
    linarith only [top,t,buffer]
  exact original_wedge_actual_polygon_first_jet_price a S cs H C K hC hK lip h reg price
    x y hx.1 hy.1 bfy

end
end EMClassification
#print axioms EMClassification.original_wedge_actual_polygon_first_jet_price
#print axioms EMClassification.original_wedge_actual_first_jet_buffered_lipschitz

