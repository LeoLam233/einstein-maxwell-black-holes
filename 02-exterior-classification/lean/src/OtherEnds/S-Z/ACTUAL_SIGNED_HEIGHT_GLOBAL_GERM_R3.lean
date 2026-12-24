import TOD6_ACTUAL_CUTOFF_COMPACT_SET_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

/-- Extend the actual signed height only after multiplying by a
cutoff equal to one on an original compact neighborhood. Its germ
is unchanged and the entire lifted cover then uses one scalar. -/
theorem other_end_actual_signed_height_global_continuous_same_germ
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (K O : Set M) (hK : IsCompact K) (hKn : K ∈ 𝓝 p)
    (hO : IsOpen O) (hKO : K ⊆ O)
    (h : M → ℝ) (hC : ContinuousOn h O) :
    ∃ f : M → ℝ, Continuous f ∧ f =ᶠ[𝓝 p] h := by
  obtain ⟨χ,hχ,_,hχO,hχOne,_⟩ := H.actualSmoothCutoff_onCompact hK hO hKO
  let f := fun y => χ y * h y
  refine ⟨f,?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro q
    by_cases hq : q ∈ O
    · exact hχ.continuous.continuousAt.mul (hC.continuousAt (hO.mem_nhds hq))
    · have hNo : q ∈ (tsupport χ)ᶜ := fun he => hq (hχO he)
      have hEv : f =ᶠ[𝓝 q] fun _ => (0:ℝ) := by
        filter_upwards [(isClosed_closure (s := support χ)).isOpen_compl.eventually_mem hNo] with y hy
        have hz : χ y = 0 := by
          by_contra hn
          exact (show y ∉ tsupport χ from hy) (subset_closure (show y ∈ support χ from hn))
        simp [f,hz]
      exact continuousAt_const.congr hEv.symm
  · filter_upwards [hKn] with y hy
    change χ y * h y = h y
    rw [hχOne hy,Pi.one_apply,one_mul]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_signed_height_global_continuous_same_germ