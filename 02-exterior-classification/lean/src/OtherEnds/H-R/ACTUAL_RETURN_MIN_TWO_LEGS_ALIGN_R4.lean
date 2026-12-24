import TOD6_OTHER_END_ACTUAL_NO_CORNER_TANGENT_ONLY_SAME_NORMAL_R3
import TOD6_OTHER_END_ACTUAL_RETURN_MIN_CUT_JET_EXCLUSION_R2
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S E : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)} {o : H.outside}

/-- At the true minimum of the original two-return-time sum,
compatible actual cut jets exclude a corner. This operates on
the genuine spacelike tangent and the same two ambient null legs. -/
theorem other_end_actual_return_minimum_two_true_legs_align
    (x : SpaceModel) (hx : H.R < ‖x‖) (B₀ : Set H.outside) (hB₀ : IsCompact B₀)
    (hne : B₀.Nonempty) (hTail : ∀ q ∈ B₀, q.val ∈ endTail H.selectedEnd.ι H.R)
    (K : Set H.outside) (p : H.outside)
    (hMin : ∀ q ∈ K, H.otherEndActualForwardArrival B₀ p + H.otherEndActualBackwardArrival B₀ p ≤
      H.otherEndActualForwardArrival B₀ q + H.otherEndActualBackwardArrival B₀ q)
    {a q b : actualPathClassCover o} (L : H.NormalLeg o a q) (R : H.NormalLeg o q b)
    (hl : L.world = 0) (hr : R.world = 0)
    (A₀ A₁ : H.outside) (hA₀ : A₀ ∈ B₀) (hA₁ : A₁ ∈ B₀)
    (h0 : CausalReach H.g H.timeDirection
      (H.flow.eval (-(H.otherEndActualBackwardArrival B₀ p)) A₀.val) (H.coverPoint o a))
    (h1 : CausalReach H.g H.timeDirection (H.coverPoint o b)
      (H.flow.eval (H.otherEndActualForwardArrival B₀ p) A₁.val))
    (D : E →L[ℝ] SpaceTimeModel) (hInj : Injective D)
    (hDim : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ SpaceTimeModel)
    (hSp : ∀ w ≠ 0, 0 < H.g (H.coverPoint o q) (D w) (D w))
    (n : SpaceTimeModel) (hUnit : H.g (H.coverPoint o q) n n = -1)
    (hOrth : ∀ w, H.g (H.coverPoint o q) n (D w) = 0)
    (hNL : H.g (H.coverPoint o q) n L.k1 < 0)
    (hNR : H.g (H.coverPoint o q) n R.k0 < 0)
    (hJet : ∀ w, ∃ c : ℝ → actualPathClassCover o, H.CoverJet o q (D w) c ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ z ∈ K, ∃ s : ℝ, H.coverPoint o (c t) = H.flow.eval s z.val) :
    ∃ s : ℝ, 0 < s ∧ R.k0 = s • L.k1 := by
  let p₀ := H.coverPoint o q
  let B : SpaceTimeModel →ₗ[ℝ] SpaceTimeModel →ₗ[ℝ] ℝ := {
    toFun := fun v => (H.g p₀ v).toLinearMap
    map_add' := by
      intro u v
      apply LinearMap.ext
      intro w
      exact congrArg (fun A : SpaceTimeModel →L[ℝ] ℝ => A w) (map_add (H.g p₀) u v)
    map_smul' := by
      intro s v
      apply LinearMap.ext
      intro w
      exact congrArg (fun A : SpaceTimeModel →L[ℝ] ℝ => A w) (map_smul (H.g p₀) s v) }
  apply other_end_actual_no_corner_from_tangent_variations_and_same_normal D B
    (actualMetric_symmetry H.g H.lorentz p₀) hInj hSp hDim n L.k1 R.k0 hUnit hOrth
    (L.k1_sq.trans hl) (R.k0_sq.trans hr) hNL hNR
  intro w hL hR
  obtain ⟨c,hc,hP⟩ := hJet w
  exact H.other_end_actual_return_minimizer_excludes_both_cut_jet_signs x hx B₀ hB₀ hne hTail
    K p hMin L R hl hr A₀ A₁ hA₀ hA₁ h0 h1 hc hP hL hR

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_return_minimum_two_true_legs_align
