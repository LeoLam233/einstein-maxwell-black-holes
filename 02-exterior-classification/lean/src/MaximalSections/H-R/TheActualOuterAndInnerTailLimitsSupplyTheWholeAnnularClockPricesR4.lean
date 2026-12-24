import C30RTod5TheOriginalEndClockAndKillingNormHaveTheirOwnExactOrbitScalarReadsR2
import Mathlib.Order.Filter.AtTopBot.Basic

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

variable {M U X : Type*} [TopologicalSpace M] [TopologicalSpace U]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel U] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
variable {H : ClassificationInput (M:=M) (S:=U)} {τ : ℝ}

theorem c30rTod5_the_actual_positive_parameter_band_has_one_true_rank_gap
    (δ : ℝ) (δp : 0<δ) :
    c30rSourceLambda δ<1 ∧ ∀ s∈Icc δ 1,c30rSourceLambda s≤c30rSourceLambda δ := by
  have d : 0<1+δ := by linarith only [δp]
  refine ⟨?_,?_⟩
  · unfold c30rSourceLambda
    exact (div_lt_one d).mpr (by linarith only [δp])
  · intro s S
    have SD : δ≤s := S.1
    have p : 0<1+s := by linarith only [δp,SD]
    unfold c30rSourceLambda
    apply (div_le_div_iff₀ p d).mpr
    nlinarith only [S.1]

/-- Each actual original AF coordinate tends to f=1 and g^{00}=-1
with its own topology of escape. For the entire positive parameter
band one cutoff radius handles all directions simultaneously,
inside any original physical chart of the same clock. Nothing
requires an AF threshold uniform as δ tends to zero. -/
theorem c30rTod5_the_original_AF_tail_pays_one_cofinal_annular_temporality_for_the_entire_fixed_positive_band
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (l : Filter X) (z : X→SpaceTimeModel)
    (room : ∀ᶠ x in l,c30rInsideSource H p (z x) ∧ c30rOriginalF H (c30rSourceRoom D p (z x))<1)
    (fAF : Tendsto (fun x=>c30rOriginalF H (c30rSourceRoom D p (z x))) l (𝓝 1))
    (gAF : Tendsto (fun x=>((c30rSourceMetric D p (z x))⁻¹) 0 0) l (𝓝 (-1:ℝ)))
    (δ : ℝ) (δp : 0<δ) :
    ∀ᶠ x in l,∀ s∈Icc δ 1,
      (s,z x)∈c30rTod5ActualOpenRawSharpRoom D Q p ∧
      ((c30rGSharpFromOriginal D Q p s (z x))⁻¹) 0 0<0 := by
  let u := c30rSourceLambda δ
  obtain ⟨u₀,h⟩ := c30rTod5_the_actual_positive_parameter_band_has_one_true_rank_gap δ δp
  let η := (1-u)^2/4
  have ηp : 0<η := div_pos (sq_pos_of_pos (sub_pos.mpr u₀)) (by norm_num)
  have f := fAF.eventually (Ioi_mem_nhds (show 1-η<(1:ℝ) by linarith only [ηp]))
  have b := gAF.eventually (Iio_mem_nhds (show (-1:ℝ)< -1+η by linarith only [ηp]))
  filter_upwards [room,f,b] with x X F B
  intro s S
  have sI : s∈Icc (0:ℝ) 1 := ⟨δp.le.trans S.1,S.2⟩
  refine c30rTod5_the_real_AF_and_inner_annuli_pay_the_sharp_clock_sign_from_their_own_original_scalar_prices
    D Q p (z x) X.1 s sI X.2 (Or.inl ⟨u,h s S,u₀,F.le,B.le⟩)

/-- At a true nondegenerate or cylindrical inner end the old
comparison clock inverse time tends to minus infinity. Only a
bound from below on the same old Killing f is needed for every
parameter including s=0. This is for the inner comparison bands,
not for the later maximal graph's own normal or lapse. -/
theorem c30rTod5_the_true_inner_comparison_tail_pays_a_single_annular_clock_for_all_parameters_through_zero
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (l : Filter X) (z : X→SpaceTimeModel)
    (room : ∀ᶠ x in l,c30rInsideSource H p (z x) ∧ c30rOriginalF H (c30rSourceRoom D p (z x))<1)
    (C : ℝ) (C₀ : 0≤C)
    (lower : ∀ᶠ x in l,-C≤c30rOriginalF H (c30rSourceRoom D p (z x)))
    (clock : Tendsto (fun x=>((c30rSourceMetric D p (z x))⁻¹) 0 0) l atBot) :
    ∀ᶠ x in l,∀ s∈Icc (0:ℝ) 1,
      (s,z x)∈c30rTod5ActualOpenRawSharpRoom D Q p ∧
      ((c30rGSharpFromOriginal D Q p s (z x))⁻¹) 0 0<0 := by
  have V := (tendsto_atBot.1 clock) (-(3+C))
  filter_upwards [room,lower,V] with x X A B
  intro s S
  exact c30rTod5_the_real_AF_and_inner_annuli_pay_the_sharp_clock_sign_from_their_own_original_scalar_prices
    D Q p (z x) X.1 s S X.2 (Or.inr ⟨C,C₀,A,B⟩)

/-- The escape conditions are on the physical zero level of the same
original stationary time. They choose the thresholds *before* the
late truncation, on whole angular sections without a pointwise
choice of depths. Afterwards every genuine switch room in that
truncation gets the exact scalar input of its full physical model
book. No comparison graph or changed clock contributes these prices. -/
theorem c30rTod5_one_cofinal_selection_of_all_real_depths_pays_the_end_clock_price_on_every_later_actual_shell
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    {I : Type*} {Y : I → Type*} [∀ i,TopologicalSpace (Y i)]
    (e : ∀ i,OpenPartialHomeomorph (C30RBase H) (ℝ×Y i)) (outer : I → Bool)
    (δ : ℝ) (δp : 0<δ)
    (AF : ∀ i,outer i=true → ∀ η>0,∃ a : ℝ,∀ x≥a,∀ y : Y i,
      let q := (e i).symm (x,y);
      1-η≤c30rOriginalF H (D.product (0,q)).val ∧
        c30rTod5OriginalTrueOrbitInverseClock D q≤ -1+η)
    (inner : ∀ i,outer i=false → ∃ C≥0,∀ u : ℝ,∃ a : ℝ,∀ x≥a,∀ y : Y i,
      let q := (e i).symm (x,y);
      -C≤c30rOriginalF H (D.product (0,q)).val ∧
        c30rTod5OriginalTrueOrbitInverseClock D q≤ -u) :
    ∃ a : I → ℝ,∀ i q,q∈(e i).source→a i≤(e i q).1→∀ s∈Icc δ 1,
      let f := c30rOriginalF H (D.product (0,q)).val
      let b := c30rTod5OriginalTrueOrbitInverseClock D q;
      (∃ lamTop : ℝ,c30rSourceLambda s≤lamTop ∧ lamTop<1 ∧ 1-(1-lamTop)^2/4≤f ∧ b≤ -1+(1-lamTop)^2/4) ∨
        (∃ C : ℝ,0≤C ∧ -C≤f ∧ b≤ -(3+C)) := by
  classical
  let lambdaTop := c30rSourceLambda δ
  let η := (1-lambdaTop)^2/4
  obtain ⟨one,le⟩ := c30rTod5_the_actual_positive_parameter_band_has_one_true_rank_gap δ δp
  have ep : 0<η := div_pos (sq_pos_of_pos (sub_pos.mpr one)) (by norm_num)
  have along (i : I) :
      ∃ a : ℝ,∀ q,q∈(e i).source→a≤(e i q).1→∀ s∈Icc δ 1,
        let f := c30rOriginalF H (D.product (0,q)).val
        let b := c30rTod5OriginalTrueOrbitInverseClock D q;
        (∃ r : ℝ,c30rSourceLambda s≤r ∧ r<1 ∧ 1-(1-r)^2/4≤f ∧ b≤ -1+(1-r)^2/4) ∨
          (∃ C : ℝ,0≤C ∧ -C≤f ∧ b≤ -(3+C)) := by
    cases R : outer i
    · obtain ⟨C,C0,F⟩ := inner i R
      obtain ⟨a,A⟩ := F (3+C)
      refine ⟨a,?_⟩
      intro q Q qa s S f b
      have h := A (e i q).1 qa (e i q).2
      have read : ((e i).symm ((e i q).1,(e i q).2))=q := (e i).left_inv Q
      change -C≤c30rOriginalF H (D.product (0,(e i).symm ((e i q).1,(e i q).2))).val ∧
        c30rTod5OriginalTrueOrbitInverseClock D ((e i).symm ((e i q).1,(e i q).2))≤ -(3+C) at h
      rw [read] at h
      exact Or.inr ⟨C,C0,h.1,h.2⟩
    · obtain ⟨a,A⟩ := AF i R η ep
      refine ⟨a,?_⟩
      intro q Q qa s S f b
      have h := A (e i q).1 qa (e i q).2
      have read : ((e i).symm ((e i q).1,(e i q).2))=q := (e i).left_inv Q
      change 1-η≤c30rOriginalF H (D.product (0,(e i).symm ((e i q).1,(e i q).2))).val ∧
        c30rTod5OriginalTrueOrbitInverseClock D ((e i).symm ((e i q).1,(e i q).2))≤ -1+η at h
      rw [read] at h
      exact Or.inl ⟨lambdaTop,le s S,one,h.1,h.2⟩
  choose a p using along
  exact ⟨a,p⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_original_AF_tail_pays_one_cofinal_annular_temporality_for_the_entire_fixed_positive_band
#print axioms EMClassification.Tod4.c30rTod5_the_true_inner_comparison_tail_pays_a_single_annular_clock_for_all_parameters_through_zero
#print axioms EMClassification.Tod4.c30rTod5_one_cofinal_selection_of_all_real_depths_pays_the_end_clock_price_on_every_later_actual_shell
