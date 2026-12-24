import TOD4_GRAPH_ACTUAL_ODD_EXTENSION_JET_R2

/-! Gluing the same physical half graph oddly preserves its
precise Lipschitz constant. The mixed case pays the two
parts of the actual straight chord, not twice its length. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraphFace_mixed_chord
    (r : ℝ) (x y : SpaceModel)
    (hx : x∈closedBall (0:SpaceModel) r) (hy : y∈closedBall (0:SpaceModel) r)
    (x₀ : 0≤x 0) (y₀ : y 0<0) :
    ∃ z∈closedBall (0:SpaceModel) r,z 0=0∧dist x z+dist z y=dist x y := by
  let t := x 0/(x 0-y 0)
  have p : 0<x 0-y 0 := by linarith only [x₀,y₀]
  have he : 0≤t := div_nonneg x₀ p.le
  have le : t≤1 := (div_le_one p).mpr (by linarith only [y₀])
  let z := (1-t) • x+t • y
  have hz : z∈closedBall (0:SpaceModel) r :=
    (convex_closedBall _ _) hx hy (sub_nonneg.mpr le) he (by ring)
  have z₀ : z 0=0 := by
    change (1-t)*x 0+t*y 0=0
    dsimp only [t]
    (field_simp; ring)
  have e₁ : x-z=t • (x-y) := by dsimp only [z]; module
  have e₂ : z-y=(1-t) • (x-y) := by dsimp only [z]; module
  refine ⟨z,hz,z₀,?_⟩
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,e₁,e₂,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg he,abs_of_nonneg (sub_nonneg.mpr le)]
  ring

theorem actualGraph_true_oddExtension_lipschitzOn
    (b : SpaceModel→ℝ) (r : ℝ) (L : NNReal)
    (lip : LipschitzOnWith L b (closedBall (0:SpaceModel) r∩{x | 0≤x 0}))
    (zero : ∀ x∈closedBall (0:SpaceModel) r,x 0=0→b x=0) :
    LipschitzOnWith L (actualGraphOddExtension b) (closedBall (0:SpaceModel) r) := by
  let B := closedBall (0:SpaceModel) r
  let E := actualGraphOddExtension b
  let J := actualGraphFaceReflect
  have Price := lipschitzOnWith_iff_dist_le_mul.mp lip
  have jdist (x y : SpaceModel) : dist (J x) (J y)=dist x y :=
    J.toLinearIsometry.isometry.dist_eq x y
  have jB (x : SpaceModel) (hx : x∈B) : J x∈B := by
    rw [mem_closedBall,dist_zero_right] at hx ⊢
    exact (J.norm_map x).trans_le hx
  have mixed (x y : SpaceModel) (hx : x∈B) (hy : y∈B) (p : 0≤x 0) (n : y 0<0) :
      dist (E x) (E y)≤(L:ℝ)*dist x y := by
    obtain ⟨z,hz,z₀,d⟩ := actualGraphFace_mixed_chord r x y hx hy p n
    have jr : 0≤J y 0 := by
      rw [actualGraphFaceReflect_normal]
      exact neg_nonneg.mpr n.le
    have a := Price x ⟨hx,p⟩ z ⟨hz,z₀.ge⟩
    have e := Price (J y) ⟨jB y hy,jr⟩ z ⟨hz,z₀.ge⟩
    rw [zero z hz z₀] at a e
    have jz : J z=z := actualGraphFaceReflect_fixes_plane z z₀
    rw [←jz, jdist,dist_comm y z] at e
    simp only [E,actualGraphOddExtension,ite_eq_left p,ite_eq_right (not_le.mpr n)]
    rw [Real.dist_eq,sub_neg_eq_add]
    rw [Real.dist_eq,sub_zero] at a e
    have t := (abs_add_le (b x) (b (J y))).trans (add_le_add a e)
    simpa only [←mul_add,d] using t
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  by_cases p : 0≤x 0
  · by_cases q : 0≤y 0
    · simpa only [E,actualGraphOddExtension,ite_eq_left p,ite_eq_left q] using Price x ⟨hx,p⟩ y ⟨hy,q⟩
    · exact mixed x y hx hy p (lt_of_not_ge q)
  · by_cases q : 0≤y 0
    · simpa only [dist_comm] using mixed y x hy hx q (lt_of_not_ge p)
    · have a : 0≤J x 0 := by rw [actualGraphFaceReflect_normal]; exact neg_nonneg.mpr (lt_of_not_ge p).le
      have b' : 0≤J y 0 := by rw [actualGraphFaceReflect_normal]; exact neg_nonneg.mpr (lt_of_not_ge q).le
      simpa only [E,actualGraphOddExtension,ite_eq_right p,ite_eq_right q,dist_neg_neg,jdist] using
        (Price (J x) ⟨jB x hx,a⟩ (J y) ⟨jB y hy,b'⟩)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphFace_mixed_chord
#print axioms EMClassification.Tod4.actualGraph_true_oddExtension_lipschitzOn
