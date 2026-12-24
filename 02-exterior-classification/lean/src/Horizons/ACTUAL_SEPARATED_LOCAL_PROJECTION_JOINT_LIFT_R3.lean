import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_WINDOW_EXACT_PROJECTION_R2
open Set Filter Function Topology
open scoped Topology
namespace EMClassification
noncomputable section
variable {A X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Continuity in a fixed separated label follows from actual
ambient continuity once the whole eventual image stays on that
label. This local statement does not merge distinct labels. -/
theorem original_actual_tendsto_from_local_projection_on_one_fixed_label
    (π : X → Y) (V : Set X) (hV : IsEmbedding (fun x : ↥V => π x))
    (f : A → X) (L : Filter A) (x : X) (hx : x ∈ V)
    (hStay : ∀ᶠ z in L, f z ∈ V)
    (hProj : Tendsto (π ∘ f) L (𝓝 (π x))) :
    Tendsto f L (𝓝 x) := by
  classical
  let g : A → ↥V := fun z => if h : f z ∈ V then ⟨f z,h⟩ else ⟨x,hx⟩
  have hgEq : (fun z => ((g z):X)) =ᶠ[L] f := hStay.mono (fun z hz => by simp [g,hz])
  have hgP : (π ∘ f) =ᶠ[L] (fun z => π (g z)) :=
    hgEq.symm.mono (fun _ h => congrArg π h)
  have hg : Tendsto g L (𝓝 (⟨x,hx⟩ : ↥V)) := by
    rw [hV.isInducing.nhds_eq_comap,tendsto_comap_iff]
    exact hProj.congr' hgP
  exact (continuous_subtype_val.continuousAt.tendsto.comp hg).congr' hgEq

theorem original_actual_persistent_label_projection_is_embedding
    (E U V W : Set X)
    (h : ∀ p ∈ U, ∃ B : OriginalLocalExteriorBranchPair E p, B.pos = V ∧ B.neg = W) :
    IsEmbedding (fun x : ↥(OriginalExteriorSideGerm.sideWindow
      (sheets:=originalExteriorSideLabels E) U V) => x.val.point) := by
  obtain ⟨L,hL⟩ := original_actual_persistent_branch_label_lifts_closed_window_reads_point E U V W h
  have hEq : (fun x : ↥(OriginalExteriorSideGerm.sideWindow
      (sheets:=originalExteriorSideLabels E) U V) => x.val.point) =
      (fun x => ((L.symm x):X)) := funext (fun x => (hL x).symm)
  rw [hEq]
  have hSub : IsEmbedding (Subtype.val : ↥(closure V ∩ U) → X) := Topology.IsEmbedding.subtypeVal
  exact hSub.comp L.symm.isEmbedding

end
end EMClassification
#print axioms EMClassification.original_actual_tendsto_from_local_projection_on_one_fixed_label
#print axioms EMClassification.original_actual_persistent_label_projection_is_embedding