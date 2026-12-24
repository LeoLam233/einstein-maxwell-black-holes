import TOD6_OTHER_END_ACTUAL_NO_STOP_STRICT_LABEL_SUBTYPE_R2
import Mathlib.Analysis.Normed.Module.Basic
open Set Filter Function Metric Topology
namespace EMClassification
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- All rays in the fixed disk preserve the *restricted* original label
space. In particular the final projection at radius one has a witness
whose physical label has never been exchanged at a switch. -/
theorem other_end_actual_fixed_disk_from_strict_label_continuation
    (π : X → Y) (K : Set X) (x : K) (r : ℝ) (W : Set Y)
    (hLocal : ∀ q : K, ∃ U ∈ 𝓝 q, InjOn (fun z : K => π z.val) U)
    (hFirst : ∀ y ∈ ball (π x.val) r,
      let P := fun s : ℝ => π x.val+s • (y-π x.val)
      ∃ c ∈ Ioc (0:ℝ) 1, ∃ A : OtherEndActualPathPrefix π P x.val 0 c,
        MapsTo A.lift (Icc 0 c) K)
    (hClose : ∀ y ∈ ball (π x.val) r,
      let P := fun s : ℝ => π x.val+s • (y-π x.val)
      ∀ c ∈ Ioc (0:ℝ) 1, ∀ F : ℝ → X, F 0 = x.val →
        ContinuousOn F (Ico 0 c) → MapsTo F (Ico 0 c) K →
        (∀ t ∈ Ico 0 c, π (F t) = P t) →
        ∃ A : OtherEndActualPathPrefix π P x.val 0 c, MapsTo A.lift (Icc 0 c) K)
    (hRight : ∀ y ∈ ball (π x.val) r,
      let P := fun s : ℝ => π x.val+s • (y-π x.val)
      ∀ c ∈ Ioo (0:ℝ) 1,
        ∀ A : OtherEndActualPathPrefix (fun z : K => π z.val) P x 0 c,
          ∃ d ∈ Ioc c 1, ∃ G : ℝ → X, G c = (A.lift c).val ∧
            ContinuousOn G (Icc c d) ∧ MapsTo G (Icc c d) K ∧
            ∀ s ∈ Icc c d, π (G s) = P s)
    (hCover : ∀ q : K, π q.val ∈ W) :
    ball (π x.val) r ⊆ W := by
  intro y hy
  let P : ℝ → Y := fun s => π x.val+s • (y-π x.val)
  obtain ⟨A⟩ := other_end_actual_no_stop_in_same_strict_label π P K x 0 1 hLocal
    (hFirst y hy) (hClose y hy) (hRight y hy)
  have hEq : π (A.lift 1).val = y := by
    simpa [P] using A.read 1 (right_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num))
  exact hEq ▸ hCover (A.lift 1)

end
end EMClassification
#print axioms EMClassification.other_end_actual_fixed_disk_from_strict_label_continuation
