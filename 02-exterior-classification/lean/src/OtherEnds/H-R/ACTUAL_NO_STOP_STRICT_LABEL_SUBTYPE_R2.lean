import TOD6_OTHER_END_ACTUAL_PREFIX_RESTRICTS_TO_STRICT_LABEL_R3
import TOD6_OTHER_END_ACTUAL_DISK_RADIUS_NO_STOP
open Set Filter Function Topology
namespace EMClassification
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [T2Space X]

/-- Openness and closed-prefix continuation are checked on the very
same high-pressure label space. Projection need only be locally injective. -/
theorem other_end_actual_no_stop_in_same_strict_label
    (π : X → Y) (P : ℝ → Y) (K : Set X) (x : K) (a b : ℝ)
    (hLocal : ∀ q : K, ∃ U ∈ 𝓝 q, InjOn (fun z : K => π z.val) U)
    (hFirst : ∃ c ∈ Ioc a b, ∃ A : OtherEndActualPathPrefix π P x.val a c,
      MapsTo A.lift (Icc a c) K)
    (hClose : ∀ c ∈ Ioc a b, ∀ F : ℝ → X, F a = x.val →
      ContinuousOn F (Ico a c) → MapsTo F (Ico a c) K →
      (∀ t ∈ Ico a c, π (F t) = P t) →
      ∃ A : OtherEndActualPathPrefix π P x.val a c, MapsTo A.lift (Icc a c) K)
    (hRight : ∀ c ∈ Ioo a b, ∀ A : OtherEndActualPathPrefix (fun z : K => π z.val) P x a c,
      ∃ d ∈ Ioc c b, ∃ G : ℝ → X, G c = (A.lift c).val ∧
        ContinuousOn G (Icc c d) ∧ MapsTo G (Icc c d) K ∧
        ∀ t ∈ Icc c d, π (G t) = P t) :
    Nonempty (OtherEndActualPathPrefix (fun z : K => π z.val) P x a b) := by
  apply other_end_actual_no_stop_when_same_label_closes_and_continues _ P x a b hLocal
  · obtain ⟨c,hc,A,hA⟩ := hFirst
    obtain ⟨B,_⟩ := other_end_actual_prefix_restricts_to_strict_label π P K x a c hc.1.le A hA
    exact ⟨c,hc,⟨B⟩⟩
  · intro c hc F hF hC hP
    obtain ⟨A,hA⟩ := hClose c hc (fun t => (F t).val) (congrArg Subtype.val hF)
      (continuous_subtype_val.comp_continuousOn hC) (fun t _ => (F t).property) hP
    obtain ⟨B,_⟩ := other_end_actual_prefix_restricts_to_strict_label π P K x a c hc.1.le A hA
    exact ⟨B⟩
  · intro c hc A
    obtain ⟨d,hd,G,hG,hC,hK,hP⟩ := hRight c hc A
    let B : OtherEndActualPathPrefix π P (A.lift c).val c d := ⟨G,hG,hC,hP⟩
    obtain ⟨D,_⟩ := other_end_actual_prefix_restricts_to_strict_label π P K (A.lift c) c d hd.1.le B hK
    exact ⟨d,hd,D.lift,D.initial,D.cont,D.read⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_no_stop_in_same_strict_label
