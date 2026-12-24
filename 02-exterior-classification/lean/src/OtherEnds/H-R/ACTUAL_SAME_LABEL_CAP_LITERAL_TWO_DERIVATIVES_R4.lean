import TOD6_OTHER_END_ACTUAL_SIDE_UNIT_NORMALS_ALL_INTRINSIC_PAIRING_R4
open Set Filter Matrix
open scoped Topology Matrix
namespace EMClassification
noncomputable section

/-- The fixed cap selected by the common far-end test field applies to
both actual constraints of the chosen original room. It is enough to
bound the cap on the intrinsic set of unit normals of that one label. -/
theorem other_end_actual_same_label_cap_gives_two_literal_inward_derivatives
    {M : Type*} [TopologicalSpace M] (j : SpaceModel → M) (x e : SpaceModel)
    (L : Filter M) (A : Set M) (h : Matrix Ix3 Ix3 ℝ)
    (f g : SpaceModel → ℝ) (v w : SpaceModel) (c d a : ℝ)
    (hL : 𝓝[A] (j x) = L)
    (hSide : ∀ᶠ y in 𝓝 x, j y ∈ A ↔ 0 < f y ∧ 0 < g y)
    (hf0 : f x = 0) (hg0 : g x = 0)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hc : 0 < c) (hd : 0 < d) (ha : 0 < a)
    (hv : endMatrixPair h v v = 1) (hw : endMatrixPair h w w = 1)
    (hF : ∀ u, fderiv ℝ f x u = c*endMatrixPair h u v)
    (hG : ∀ u, fderiv ℝ g x u = d*endMatrixPair h u w)
    (hCap : ∀ n, OtherEndExactWrittenSideUnitNormalAt j x L h n →
      a ≤ endMatrixPair h e n) :
    a ≤ endMatrixPair h e v ∧ a ≤ endMatrixPair h e w ∧
    0 < fderiv ℝ f x e ∧ 0 < fderiv ℝ g x e := by
  have hNonzero (F : SpaceModel → ℝ) (u : SpaceModel) (b : ℝ)
      (hb : 0 < b) (hU : endMatrixPair h u u = 1)
      (hD : ∀ z, fderiv ℝ F x z = b*endMatrixPair h z u) :
      fderiv ℝ F x ≠ 0 := by
    intro he
    have hEq := hD u
    rw [he,_root_.zero_apply,hU,mul_one] at hEq
    exact hb.ne' hEq.symm
  have hV := hCap v ⟨A,f,g,c,hL,hSide,hf0,hg0,hf,hg,hNonzero g w d hd hw hG,hc,hv,hF⟩
  have hW := hCap w ⟨A,g,f,d,hL,hSide.mono (fun _ h => h.trans and_comm),hg0,hf0,hg,hf,
    hNonzero f v c hc hv hF,hd,hw,hG⟩
  exact ⟨hV,hW,by rw [hF]; exact mul_pos hc (ha.trans_le hV),
    by rw [hG]; exact mul_pos hd (ha.trans_le hW)⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_label_cap_gives_two_literal_inward_derivatives
