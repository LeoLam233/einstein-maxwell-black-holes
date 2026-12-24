import TOD2_WEDGE_PHYSICAL_HESSIAN
import Mathlib.Tactic.GCongr

/-! Difference of the two true Christoffel graph equations from
the same ambient metric. Four multilinear differences are paid:
the conormal, the connection point, and the two tangent lifts.
This is the substantive input to the short-ray continuation. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 3300000
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

def normWedgeTangentMap (L : (ℝ×E) ≃L[ℝ] F) (p : E→L[ℝ]ℝ) : E→L[ℝ]F :=
  L.toContinuousLinearMap.comp (p.prod (ContinuousLinearMap.id ℝ E))

def normWedgeConormalMap (L : (ℝ×E) ≃L[ℝ]F) (p : E→L[ℝ]ℝ) : F→L[ℝ]ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ E).comp L.symm.toContinuousLinearMap-
    (p.comp (ContinuousLinearMap.snd ℝ ℝ E)).comp L.symm.toContinuousLinearMap

theorem norm_wedge_four_linear_price
    (N : F→L[ℝ]ℝ) (G : F→L[ℝ]F→L[ℝ]F) (U V : E→L[ℝ]F) (a b : E) :
    ‖N (G (U a) (V b))‖≤‖N‖*‖G‖*‖U‖*‖V‖*‖a‖*‖b‖ := by
  calc
    _ ≤ ‖N‖*(‖G (U a)‖*‖V b‖) := (N.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((G (U a)).le_opNorm _) (norm_nonneg _))
    _ ≤ ‖N‖*((‖G‖*(‖U‖*‖a‖))*(‖V‖*‖b‖)) := by
      gcongr
      · exact (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left (U.le_opNorm _) (norm_nonneg _))
      · exact V.le_opNorm _
    _ = _ := by ring

theorem norm_wedge_two_real_rows_gap
    (N₀ N₁ : F→L[ℝ]ℝ) (G₀ G₁ : F→L[ℝ]F→L[ℝ]F)
    (T₀ T₁ : E→L[ℝ]F) (a b : E) (C δ : ℝ) (hC : 0≤C) (hδ : 0≤δ)
    (_n₀ : ‖N₀‖≤C) (n₁ : ‖N₁‖≤C) (g₀ : ‖G₀‖≤C) (g₁ : ‖G₁‖≤C)
    (t₀ : ‖T₀‖≤C) (t₁ : ‖T₁‖≤C)
    (dn : ‖N₀-N₁‖≤C*δ) (dg : ‖G₀-G₁‖≤C*δ) (dt : ‖T₀-T₁‖≤C*δ) :
    ‖N₀ (G₀ (T₀ a) (T₀ b))-N₁ (G₁ (T₁ a) (T₁ b))‖≤4*C^4*δ*‖a‖*‖b‖ := by
  let u := (N₀-N₁) (G₀ (T₀ a) (T₀ b))
  let v := N₁ ((G₀-G₁) (T₀ a) (T₀ b))
  let w := N₁ (G₁ ((T₀-T₁) a) (T₀ b))
  let z := N₁ (G₁ (T₁ a) ((T₀-T₁) b))
  have E₀ : N₀ (G₀ (T₀ a) (T₀ b))-N₁ (G₁ (T₁ a) (T₁ b))=u+v+w+z := by
    unfold u v w z
    simp only [sub_apply,map_sub]
    abel
  let x := C^4*δ*‖a‖*‖b‖
  have one : ‖u‖≤x := by
    calc
      _ ≤ ‖N₀-N₁‖*‖G₀‖*‖T₀‖*‖T₀‖*‖a‖*‖b‖ := norm_wedge_four_linear_price _ _ _ _ _ _
      _ ≤ (C*δ)*C*C*C*‖a‖*‖b‖ := by gcongr
      _ = x := by unfold x;ring
  have two : ‖v‖≤x := by
    calc
      _ ≤ ‖N₁‖*‖G₀-G₁‖*‖T₀‖*‖T₀‖*‖a‖*‖b‖ := norm_wedge_four_linear_price _ _ _ _ _ _
      _ ≤ C*(C*δ)*C*C*‖a‖*‖b‖ := by gcongr
      _ = x := by unfold x;ring
  have three : ‖w‖≤x := by
    calc
      _ ≤ ‖N₁‖*‖G₁‖*‖T₀-T₁‖*‖T₀‖*‖a‖*‖b‖ := norm_wedge_four_linear_price _ _ _ _ _ _
      _ ≤ C*C*(C*δ)*C*‖a‖*‖b‖ := by gcongr
      _ = x := by unfold x;ring
  have four : ‖z‖≤x := by
    calc
      _ ≤ ‖N₁‖*‖G₁‖*‖T₁‖*‖T₀-T₁‖*‖a‖*‖b‖ := norm_wedge_four_linear_price _ _ _ _ _ _
      _ ≤ C*C*C*(C*δ)*‖a‖*‖b‖ := by gcongr
      _ = x := by unfold x;ring
  rw [E₀]
  have q₁ := norm_add_le u v
  have q₂ := norm_add_le (u+v) w
  have q₃ := norm_add_le (u+v+w) z
  rw [show 4*C^4*δ*‖a‖*‖b‖=4*x by unfold x; ring]
  linarith only [q₁,q₂,q₃,one,two,three,four]

theorem norm_wedge_actual_two_sheet_gap_control
    (G : Cov2) (L : (ℝ×E) ≃L[ℝ] F) (p q : E→ℝ) (x : E)
    (hp : ContDiffAt ℝ (1+1) p x) (hq : ContDiffAt ℝ (1+1) q x)
    (tg : ∀h∈({p,q}:Set (E→ℝ)),∀a b,
      normWedgeConormal L h x (immersionSecond G (normWedgeGraph L h) x a b)=0)
    (C : ℝ) (hC : 0≤C)
    (Γ : (E→ℝ)→F→L[ℝ]F→L[ℝ]F) (hΓ : ∀h,Γ h=chartGamma G (normWedgeGraph L h x))
    (T : (E→ℝ)→E→L[ℝ]F) (hT : ∀h,T h=normWedgeTangentMap L (fderiv ℝ h x))
    (N : (E→ℝ)→F→L[ℝ]ℝ) (hN : ∀h,N h=normWedgeConormalMap L (fderiv ℝ h x))
    (sz : ∀h∈({p,q}:Set (E→ℝ)),‖Γ h‖≤C ∧ ‖T h‖≤C ∧ ‖N h‖≤C)
    (gap : let d := |p x-q x|+‖fderiv ℝ p x-fderiv ℝ q x‖
      ‖Γ p-Γ q‖≤C*d ∧ ‖T p-T q‖≤C*d ∧ ‖N p-N q‖≤C*d) :
    ‖fderiv ℝ (fderiv ℝ p) x-fderiv ℝ (fderiv ℝ q) x‖≤
      4*C^4*(|p x-q x|+‖fderiv ℝ p x-fderiv ℝ q x‖) := by
  let d := |p x-q x|+‖fderiv ℝ p x-fderiv ℝ q x‖
  have d0 : 0≤d := add_nonneg (abs_nonneg _) (norm_nonneg _)
  have pI : p∈({p,q}:Set (E→ℝ)) := by simp
  have qI : q∈({p,q}:Set (E→ℝ)) := by simp
  obtain ⟨g₀,t₀,n₀⟩ := sz p pI
  obtain ⟨g₁,t₁,n₁⟩ := sz q qI
  obtain ⟨dg,dt,dn⟩ := gap
  have row (h : E→ℝ) (hd : ContDiffAt ℝ (1+1) h x)
      (hi : h∈({p,q}:Set (E→ℝ))) (a b : E) :
      fderiv ℝ (fderiv ℝ h) x a b=-(N h (Γ h (T h a) (T h b))) := by
    rw [hΓ,hT,hN]
    exact norm_wedge_actual_hessian_from_totally_geodesic G L h x a b hd (tg h hi a b)
  have c₀ : 0≤4*C^4*d := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ c₀
  intro a
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg c₀ (norm_nonneg _))
  intro b
  simp only [sub_apply,row p hp pI,row q hq qI,neg_sub_neg,norm_sub_rev]
  exact norm_wedge_two_real_rows_gap (N p) (N q) (Γ p) (Γ q) (T p) (T q) a b C d hC d0
    n₀ n₁ g₀ g₁ t₀ t₁ dn dg dt

end
end EMClassification
#print axioms EMClassification.norm_wedge_four_linear_price
#print axioms EMClassification.norm_wedge_two_real_rows_gap
#print axioms EMClassification.norm_wedge_actual_two_sheet_gap_control
