import DOC_CAUSAL_RESTRICTION_R2
import DOC_SET_GEOMETRY_R2

namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The original GH input pays no chronological loop in the same selected D∞.
The circular argument is avoided by the previously verified same-domain
restriction of true ambient timelike arcs. -/
theorem ClassificationInput.outside_chronological_irrefl
    (H : ClassificationInput (M:=M) (S:=S)) (p : H.outside) :
    ¬ Chronological H.g H.timeDirection p.val p.val := by
  exact @chronological_no_cycle_on_actual_chronoPastFuture M _ _ H.hausdorff H.g H.timeDirection
    (saturation H.flow (endTail H.selectedEnd.ι H.R)) H.globally_hyperbolic.1 p

/-- Real strict ambient chronology between exterior points restricts to the
same physical causal relation that the original GH diamonds concern. -/
theorem ClassificationInput.outside_causal_of_chronological
    (H : ClassificationInput (M:=M) (S:=S)) {p q : H.outside}
    (hpq : Chronological H.g H.timeDirection p.val q.val) :
    CausalIn H.g H.timeDirection H.outside p q :=
  chronological_to_relative_actual H.g H.timeDirection
    (saturation H.flow (endTail H.selectedEnd.ι H.R)) hpq p.property q.property

end EMClassification

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- A chronologically ordered pair of events on the same actual future
timelike stationary end line. The chart need not make the stationary field
equal to any coordinate vector in the rest of the exterior. -/
theorem actualStationaryLine_chronological (g : MetricField M) (V : (x : M) → TVec x)
    (φ : StationaryFlow M) (T : (x : M) → TVec x) (generated : Generates φ T) (x : M)
    (timelikeLine : ∀ t, FutureTimelike g V (φ.eval t x) (T (φ.eval t x)))
    {a b : ℝ} (hab : a < b) : Chronological g V (φ.eval a x) (φ.eval b x) := by
  let c : ℝ → M := fun s => φ.eval s x
  let α := positiveAffineCut a b
  obtain ⟨smooth, hvel⟩ := generated x
  have hc : Continuous c := smooth.continuous
  have hα : Continuous α := by unfold α positiveAffineCut; fun_prop
  apply Relation.TransGen.single
  refine ⟨c ∘ α, ?_, ?_, (hc.comp hα).continuousOn, ?_⟩
  · simp [c,α,positiveAffineCut]
  · change c (a+(b-a)*1) = c b
    exact congrArg c (by ring)
  · intro t _
    have hdc : MDifferentiableAt RModel STModel c (α t) :=
      smooth.contMDiffAt.mdifferentiableAt (by simp)
    have hda : MDifferentiableAt RModel RModel α t :=
      mdifferentiableAt_iff_differentiableAt.mpr (positiveAffineCut_hasDerivAt a b t).differentiableAt
    refine ⟨hdc.comp t hda, ?_⟩
    change FutureTimelike g V (c (α t)) (velocity (c ∘ α) t)
    rw [velocity_positiveAffineCut c a b t hdc]
    change FutureTimelike g V (φ.eval (α t) x) ((b-a) • velocity c (α t))
    rw [hvel (α t)]
    obtain ⟨hT,hTV⟩ := timelikeLine (α t)
    have hs : 0 < b-a := sub_pos.mpr hab
    constructor
    · simpa [map_smul,smul_eq_mul,mul_assoc] using mul_neg_of_pos_of_neg hs (mul_neg_of_pos_of_neg hs hT)
    · simpa [map_smul,smul_eq_mul] using mul_neg_of_pos_of_neg hs hTV

end EMClassification

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- The two original far paths, with their own positive travel times, bound
every translate by two events on a single actual stationary end line. -/
theorem translateFarPieceSandwich (g : MetricField M) (V : (x : M) → TVec x)
    (φ : StationaryFlow M)
    (preserves : ∀ t ⦃x y⦄, Chronological g V x y → Chronological g V (φ.eval t x) (φ.eval t y))
    (base z : M) (C D : ℝ)
    (out : Chronological g V base (φ.eval C z))
    (back : Chronological g V z (φ.eval D base)) (t : ℝ) :
    Chronological g V (φ.eval (t-C) base) (φ.eval t z) ∧
      Chronological g V (φ.eval t z) (φ.eval (t+D) base) := by
  constructor
  · have h := preserves (t-C) out
    rw [← φ.add (t-C) C z, sub_add_cancel] at h
    exact h
  · have h := preserves t back
    rw [← φ.add t D base] at h
    exact h

end EMClassification

#print axioms EMClassification.ClassificationInput.outside_chronological_irrefl
#print axioms EMClassification.ClassificationInput.outside_causal_of_chronological
#print axioms EMClassification.actualStationaryLine_chronological
#print axioms EMClassification.translateFarPieceSandwich
