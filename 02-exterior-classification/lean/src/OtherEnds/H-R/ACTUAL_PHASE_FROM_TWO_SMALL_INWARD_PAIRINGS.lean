import TOD6_OTHER_END_ACTUAL_SAME_SITE_FIXED_GAP_FALSE
open Set Filter Function
open scoped Topology Manifold Matrix BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Pointwise true original corner eigenslots and two uniform signed
pairing estimates produce all four vanishing eigenvalues along any
same-label escaping sequence without selecting fresh frames. -/
theorem OriginalKIDEndContext.other_end_actual_native_phase_from_two_common_inward_pairings
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) {L : Type*}
    (x v w : L → SpaceModel) (s : ℝ) (u d : L → ℝ)
    (hSmallU : ∀ ε > 0, ∃ R : ℝ, ∀ q : L, R < ‖x q‖ → |u q| < ε)
    (hSmallD : ∀ ε > 0, ∃ R : ℝ, ∀ q : L, R < ‖x q‖ → |d q| < ε)
    (hRows : ∃ R : ℝ, ∀ l : L, R < ‖x l‖ →
      let k : Ix4 → ℝ := Fin.cases 1 (fun i : Ix3 => v l i)
      let m : Ix4 → ℝ := Fin.cases 1 (fun i : Ix3 => w l i)
      let G := Q.actualOtherEndNativeFrameMetric (x l)
      let F := Q.actualOtherEndNativeKillingSkewMatrix (x l)
      let D := Tod4.physicalPointDual G F s
      (∀ j, ∑ i, k i*F i j = u l*(∑ i, k i*G i j)) ∧
      (∀ j, ∑ i, m i*F i j = (-u l)*(∑ i, m i*G i j)) ∧
      (∀ j, ∑ i, k i*D i j = d l*(∑ i, k i*G i j)) ∧
      (∀ j, ∑ i, m i*D i j = (-d l)*(∑ i, m i*G i j)) ∧
      (∑ i, Q.normOriginalKIDValueVec (x l) i*k i = 0) ∧
      (∑ i, Q.normOriginalKIDValueVec (x l) i*m i = 0)) :
    ∀ q : ℕ → L, Tendsto (fun n => ‖x (q n)‖) atTop atTop →
      ∃ α β γ δ : ℕ → ℝ,
        Tendsto α atTop (𝓝 0) ∧ Tendsto β atTop (𝓝 0) ∧
        Tendsto γ atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
        Q.otherEndNativeTrueCornerPhase (x ∘ q) (v ∘ q) (w ∘ q) s α β γ δ := by
  intro q hX
  have hZero (b : L → ℝ) (hB : ∀ ε > 0, ∃ R : ℝ, ∀ q : L, R < ‖x q‖ → |b q| < ε) :
      Tendsto (b ∘ q) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨R,hR⟩ := hB ε hε
    filter_upwards [hX.eventually (eventually_gt_atTop R)] with n hn
    simpa only [Function.comp_apply,Real.dist_eq,sub_zero] using hR (q n) hn
  have hU := hZero u hSmallU
  have hD := hZero d hSmallD
  obtain ⟨R,hR⟩ := hRows
  have hNear : ∀ᶠ n in atTop, R < ‖x (q n)‖ := hX.eventually (eventually_gt_atTop R)
  refine ⟨u ∘ q,fun n => -u (q n),d ∘ q,fun n => -d (q n),hU,?_,hD,?_,?_⟩
  · simpa only [Function.comp_apply,neg_zero] using hU.neg
  · simpa only [Function.comp_apply,neg_zero] using hD.neg
  · unfold OriginalKIDEndContext.otherEndNativeTrueCornerPhase
    exact ⟨fun j => hNear.mono (fun n hn => (hR (q n) hn).1 j),
      fun j => hNear.mono (fun n hn => (hR (q n) hn).2.1 j),
      fun j => hNear.mono (fun n hn => (hR (q n) hn).2.2.1 j),
      fun j => hNear.mono (fun n hn => (hR (q n) hn).2.2.2.1 j),
      hNear.mono (fun n hn => (hR (q n) hn).2.2.2.2.1),
      hNear.mono (fun n hn => (hR (q n) hn).2.2.2.2.2)⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_native_phase_from_two_common_inward_pairings
