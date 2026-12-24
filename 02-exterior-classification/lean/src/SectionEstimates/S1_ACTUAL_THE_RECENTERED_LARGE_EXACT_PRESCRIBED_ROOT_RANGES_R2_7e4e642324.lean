import TOD4_TOD5_S1_ACTUAL_THE_INTRINSIC_VISIBLE_BASE_READS_ONLY_TRUE_RETURNS_IN_A_LARGER_SELECTED_VERTICAL_WINDOW

/-! The large exact chart is fixed first, then the genuine short source. The
endpoints can be far outside the final open source: the root gap need only
meet an arbitrarily small central time window. This follows at once from
the receiving old label lying in the closed interval at its original clock,
and covers ordinary single-sheet and collapsed natural corner in one proof. -/
namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology
noncomputable section

set_option maxHeartbeats 2400000 in
theorem actualS1_any_large_exact_rectangle_recentred_at_an_old_label_reads_the_true_visible_short_quotient_without_measuring_both_roots_inside_the_short_source
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U D : Set X) (φ : ℝ×X → X) (r : ℝ) (A : ActualS1ShortLocalFlowData U φ r)
    (e : ℝ×Y → X) (a : ℝ) (y₀ : Y) (lo hi : Y → ℝ)
    (lc : ContinuousAt lo y₀) (hc : ContinuousAt hi y₀)
    (anchor : a ∈ Icc (lo y₀) (hi y₀))
    (center : ∀ y, e (a,y) ∈ U)
    (H : ∀ᶠ q in 𝓝 (a,y₀),e q ∈ U)
    (move : ∀ y t, t ∈ Ioo (-r) r → φ (t,e (a,y)) = e (a+t,y))
    (visibility : ∀ y t, t ∈ Ioo (-r) r →
      (e (a+t,y) ∈ D ↔ lo y < a+t ∧ a+t < hi y)) :
    let R := actualS1ShortLocalFlowSetoid U φ r A
    let p : U → Quotient R := Quotient.mk R
    let β : Y → Quotient R := fun y => p ⟨e (a,y),center y⟩
    ∃ V : Set Y, IsOpen V ∧ y₀ ∈ V ∧
      ∀ y ∈ V, β y ∈ p '' (Subtype.val ⁻¹' D) ↔ lo y < hi y := by
  intro R p β
  obtain ⟨J,Jn,O,On,P⟩ := mem_nhds_prod_iff.mp
    (show e ⁻¹' U ∈ 𝓝 (a,y₀) from H)
  obtain ⟨q,q0,Jq⟩ := Metric.mem_nhds_iff.mp Jn
  let d := min q r
  have d0 : 0 < d := lt_min q0 A.positive
  have dr : d ≤ r := min_le_right _ _
  have dq : d ≤ q := min_le_left _ _
  have inside (y : Y) (Y : y ∈ O) (t : ℝ) (T : t ∈ Ioo (-d) d) : e (a+t,y) ∈ U := by
    apply P
    refine ⟨Jq ?_,Y⟩
    rw [mem_ball,Real.dist_eq,show a+t-a=t by ring,abs_lt]
    exact ⟨(neg_le_neg dq).trans_lt T.1,T.2.trans_le dq⟩
  have a0 : a-d < a := by linarith only [d0]
  have a1 : a < a+d := by linarith only [d0]
  have L : ∀ᶠ y in 𝓝 y₀, lo y < a+d :=
    lc.tendsto.eventually (isOpen_Iio.mem_nhds (anchor.1.trans_lt a1))
  have B : ∀ᶠ y in 𝓝 y₀, a-d < hi y :=
    hc.tendsto.eventually (isOpen_Ioi.mem_nhds (a0.trans_le anchor.2))
  obtain ⟨V,E,Vo,Y0⟩ := mem_nhds_iff.mp ((show ∀ᶠ y in 𝓝 y₀,y∈O from On).and (L.and B))
  refine ⟨V,Vo,Y0,?_⟩
  intro y Y
  have Y' := E Y
  constructor
  · rintro ⟨z,Z,Q⟩
    obtain ⟨t,T,W⟩ : ∃ t∈Icc (-r) r,φ (t,e (a,y))=z.val := Quotient.exact Q.symm
    have T₂ : t∈Icc (-(2*r)) (2*r) :=
      ⟨by linarith only [A.positive,T.1],by linarith only [A.positive,T.2]⟩
    have T' : t ∈ Ioo (-r) r :=
      abs_lt.mp (A.nonreturn _ (center y) z.val z.property t T₂ W)
    have zD : e (a+t,y) ∈ D := by rw [← move y t T', W]; exact Z
    have O' := (visibility y t T').mp zD
    exact O'.1.trans O'.2
  · intro gap
    have lB : max (lo y) (a-d) < min (hi y) (a+d) := by
      apply max_lt_iff.mpr
      exact ⟨lt_min gap Y'.2.1,lt_min Y'.2.2 (a0.trans a1)⟩
    obtain ⟨b,B0,B1⟩ := exists_between lB
    have lower : lo y < b := (le_max_left _ _).trans_lt B0
    have upper : b < hi y := B1.trans_le (min_le_left _ _)
    let t := b-a
    have q0 : a-d < b := (le_max_right _ _).trans_lt B0
    have q1 : b < a+d := B1.trans_le (min_le_right _ _)
    have T : t ∈ Ioo (-d) d :=
      ⟨by dsimp [t]; linarith only [q0],by dsimp [t]; linarith only [q1]⟩
    have Tr : t ∈ Ioo (-r) r := ⟨(neg_le_neg dr).trans_lt T.1,T.2.trans_le dr⟩
    have Eq : a+t=b := by dsimp [t]; ring
    have UD : e (a+t,y) ∈ U := inside y Y'.1 t T
    refine ⟨⟨e (a+t,y),UD⟩,(visibility y t Tr).mpr (by rw [Eq]; exact ⟨lower,upper⟩),?_⟩
    symm
    exact Quotient.sound (show R.r ⟨e (a,y),center y⟩ ⟨e (a+t,y),UD⟩ from
      ⟨t,Ioo_subset_Icc_self Tr,move y t Tr⟩)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_any_large_exact_rectangle_recentred_at_an_old_label_reads_the_true_visible_short_quotient_without_measuring_both_roots_inside_the_short_source
