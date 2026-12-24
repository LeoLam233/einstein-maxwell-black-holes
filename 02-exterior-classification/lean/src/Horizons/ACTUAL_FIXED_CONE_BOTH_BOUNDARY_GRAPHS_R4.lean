import TOD6_HORIZON_ACTUAL_FIXED_CONE_BOUNDARY_GRAPH

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- Both original boundaries are read in one product cone. Only the
time sign in the chart parameters of the second proof reverses. -/
theorem horizon_fixed_cone_read_both_boundaries
    {M : Type*} [TopologicalSpace M] {P F : Set M}
    (Φ : ℝ × SpaceModel → M) (R : M → M → Prop)
    (δ : ℝ) (hδ : 0 < δ)
    (hP : IsOpen P) (hF : IsOpen F)
    (h0P : Φ 0 ∈ frontier P) (h0F : Φ 0 ∈ frontier F)
    (hcont : ContinuousOn Φ (ball 0 δ))
    (hopen : ∀ U ⊆ ball 0 δ, IsOpen U → IsOpen (Φ '' U))
    (hcone : ∀ x ∈ ball 0 δ, ∀ y ∈ ball 0 δ, x.1 < y.1 →
      ‖y.2-x.2‖ < δ*(y.1-x.1) → R (Φ x) (Φ y))
    (hpast : ∀ {x y : M}, y ∈ P → R x y → x ∈ P)
    (hfuture : ∀ {x y : M}, x ∈ F → R x y → y ∈ F) :
    ∃ r > 0, ∃ d > 0, ∃ KPlus KMinus : NNReal,
      ∃ bPlus bMinus : SpaceModel → ℝ,
      LipschitzWith KPlus bPlus ∧ LipschitzWith KMinus bMinus ∧ bPlus 0 = 0 ∧ bMinus 0 = 0 ∧
      ∀ y ∈ Ioo (-d) d ×ˢ ball (0:SpaceModel) r,
        (Φ y ∈ P ∩ F ↔ bMinus y.2 < y.1 ∧ y.1 < bPlus y.2) ∧
        (Φ y ∈ frontier P ↔ y.1 = bPlus y.2) ∧
        (Φ y ∈ frontier F ↔ y.1 = bMinus y.2) := by
  obtain ⟨r₁,hr₁,d₁,hd₁,K₁,b₁,hb₁,h₁,hg₁⟩ :=
    horizon_fixed_cone_boundary_graph Φ R δ hδ hP h0P hcont hopen hcone hpast
  let J : (ℝ × SpaceModel) ≃ₜ (ℝ × SpaceModel) :=
    (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl SpaceModel)
  have hj (z : ℝ × SpaceModel) : J z = (-z.1,z.2) := rfl
  have hJ (z : ℝ × SpaceModel) (hz : z ∈ ball (0:ℝ × SpaceModel) δ) :
      J z ∈ ball (0:ℝ × SpaceModel) δ := by
    simpa only [Metric.mem_ball,dist_zero_right,hj,Prod.norm_def,norm_neg] using hz
  let Ψ := Φ ∘ J
  have hΨ0 : Ψ 0 ∈ frontier F := by
    have h : J (0:ℝ × SpaceModel) = 0 := by ext <;> simp [hj]
    simpa only [Ψ,Function.comp_apply,h] using h0F
  have hΨC : ContinuousOn Ψ (ball 0 δ) :=
    hcont.comp J.continuous.continuousOn hJ
  have hΨO (U : Set (ℝ × SpaceModel)) (hU : U ⊆ ball 0 δ) (hO : IsOpen U) :
      IsOpen (Ψ '' U) := by
    change IsOpen ((Φ ∘ J) '' U)
    have hEqImage : Φ '' (J '' U) = (Φ ∘ J) '' U := image_image Φ J U
    rw [←hEqImage]
    exact hopen _ (image_subset_iff.mpr (fun z hz => hJ z (hU hz))) (J.isOpenMap _ hO)
  have hΨCone : ∀ x ∈ ball 0 δ, ∀ y ∈ ball 0 δ, x.1 < y.1 →
      ‖y.2-x.2‖ < δ*(y.1-x.1) → R (Ψ y) (Ψ x) := by
    intro x hx y hy ht hs
    apply hcone (J y) (hJ y hy) (J x) (hJ x hx)
    · change -y.1 < -x.1
      linarith only [ht]
    · change ‖x.2-y.2‖ < δ*(-x.1 - -y.1)
      rwa [norm_sub_rev,neg_sub_neg]
  obtain ⟨r₂,hr₂,d₂,hd₂,K₂,b₂,hb₂,h₂,hg₂⟩ :=
    horizon_fixed_cone_boundary_graph Ψ (fun x y => R y x) δ hδ hF hΨ0 hΨC hΨO hΨCone hfuture
  refine ⟨min r₁ r₂,lt_min hr₁ hr₂,min d₁ d₂,lt_min hd₁ hd₂,K₁,K₂,b₁,-b₂,
    hb₁,hb₂.neg,h₁,by simp only [Pi.neg_apply,h₂,neg_zero],?_⟩
  intro y hy
  have hy₁ : y ∈ Ioo (-d₁) d₁ ×ˢ ball (0:SpaceModel) r₁ :=
    ⟨abs_lt.mp ((abs_lt.mpr hy.1).trans_le (min_le_left ..)),
      ball_subset_ball (min_le_left ..) hy.2⟩
  have hy₂ : J y ∈ Ioo (-d₂) d₂ ×ˢ ball (0:SpaceModel) r₂ := by
    refine ⟨abs_lt.mp ?_,?_⟩
    · simpa only [hj,abs_neg] using (abs_lt.mpr hy.1).trans_le (min_le_right d₁ d₂)
    · simpa only [hj] using (ball_subset_ball (min_le_right r₁ r₂) hy.2)
  have H₁ := hg₁ y hy₁
  have H₂ := hg₂ (J y) hy₂
  have hEq : Ψ (J y) = Φ y := by
    have h : J (J y) = y := by ext <;> simp [hj]
    exact congrArg Φ h
  rw [hEq] at H₂
  have hread : Φ y ∈ F ↔ -b₂ y.2 < y.1 := H₂.1.trans ⟨by
    change (-y.1 < b₂ y.2) → _
    intro h
    linarith only [h], by
    change _ → -y.1 < b₂ y.2
    intro h
    linarith only [h]⟩
  refine ⟨?_,H₁.2,?_⟩
  · rw [Set.mem_inter_iff,H₁.1,hread]
    exact and_comm
  · change Φ y ∈ frontier F ↔ y.1 = -b₂ y.2
    have hh := H₂.2
    change Φ y ∈ frontier F ↔ -y.1 = b₂ y.2 at hh
    exact hh.trans neg_eq_iff_eq_neg

end
end EMClassification
#print axioms EMClassification.horizon_fixed_cone_read_both_boundaries
