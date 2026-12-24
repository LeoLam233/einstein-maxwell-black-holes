import TOD6_HORIZON_ACTUAL_ORIGINAL_UNIT_NULL_MINIMAL_CAUSAL_FLOW_R2
import TOD6_HORIZON_ACTUAL_POSITIVE_NULL_PHASE_CUT_EDGE_R3
import TOD6_HORIZON_ACTUAL_COFINAL_ORIGINAL_EXTERIOR_BOUNDARY_R2
import TOD6_HORIZON_ACTUAL_MINIMAL_BOUNDARY_TRICHOTOMY_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The true compact causal limit of the original confined null arc
lies on one ordinary original horizon or the closed corner, and
only its cofinal positive-time trace is used to locate it. -/
theorem ClassificationInput.original_cut_compact_null_limit_same_horizon_or_corner
    (H : ClassificationInput (M:=M) (S:=S)) (O : (x : M) → TVec x)
    (K : Set M) (hK : IsCompact K)
    (hV : ∀ p z, z ∈ (extChartAt STModel p).target → ContDiffAt ℝ ∞ (writtenTime O p) z)
    (hT : ∀ x ∈ K, H.g x (O x) (O x) < 0)
    (c : ℝ → M × SpaceTimeModel) (h : ∀ t > 0, H.OriginalNormalizedNullAt O c t)
    (hOrbit : ∀ t ≥ 0, (⟨c t⟩ : OriginalHorizonPhase M) ∈ H.originalAuxUnitNullPhysicalPhase O K)
    (hCl : ∀ t > 0, (c t).1 ∈ closure (range H.cut.inclusion))
    (hExterior : ∀ t > 0, (c t).1 ∈ closure H.outside) :
    let A := horizonActualOneSidedPhaseTail (fun s => (⟨c s⟩ : OriginalHorizonPhase M))
    let P : A → M := fun x => x.val.raw.1
    ∃ φ : StationaryFlow A, (∀ s, Continuous (φ.eval s)) ∧
      (∀ x t, H.OriginalNormalizedNullAt O (fun s => (φ.eval s x).val.raw) t) ∧
      (∀ t ≥ 0, ∀ x, CausalReach H.g H.timeDirection (P x) (P (φ.eval t x))) ∧
      ∃ L : Set A, IsCompact L ∧ L.Nonempty ∧
        (∀ s, MapsTo (φ.eval s) L L) ∧
        (∀ B : Set A, IsCompact B → B.Nonempty → B ⊆ L →
          (∀ s, MapsTo (φ.eval s) B B) → B = L) ∧
        (MapsTo P L H.Hplus ∨ MapsTo P L H.Hminus ∨
          MapsTo P L (H.HplusClosed ∩ H.HminusClosed)) := by
  let _ : T2Space (OriginalHorizonPhase M) := H.original_horizon_phase_t2
  dsimp only
  let d : ℝ → OriginalHorizonPhase M := fun s => ⟨c s⟩
  let P : horizonActualOneSidedPhaseTail d → M := fun x => x.val.raw.1
  have hP : Continuous P := original_horizon_phase_base_continuous.comp continuous_subtype_val
  have hFuture (t : ℝ) (ht : 0 < t) : FutureCausal H.g H.timeDirection (c t).1 (c t).2 :=
    H.original_aux_unit_null_physical_phase_future O K (d t) (hOrbit t ht.le)
  have hEdge := H.original_positive_null_phase_in_cut_closure_lies_in_edge O c h hFuture hCl
  let V : Set M := sliceEdge (range H.cut.inclusion) ∩ closure H.outside
  have hClosed : IsClosed V := H.actual_full_cut_original_edge_closed.inter isClosed_closure
  have hImage : d '' Ici (1:ℝ) ⊆ (fun x : OriginalHorizonPhase M => x.raw.1) ⁻¹' V := by
    rintro _ ⟨s,hs,rfl⟩
    have hp : 0 < s := zero_lt_one.trans_le hs
    exact ⟨hEdge s hp,hExterior s hp⟩
  have hBoundary : ∀ x : horizonActualOneSidedPhaseTail d, P x ∈ closure H.outside ∧ P x ∉ H.outside := by
    intro x
    have hx := closure_minimal hImage (hClosed.preimage original_horizon_phase_base_continuous)
      (mem_iInter.mp x.property 1)
    exact ⟨hx.2,Set.disjoint_left.mp H.actual_full_cut_edge_disjoint_exterior hx.1⟩
  obtain ⟨_,φ,hCont,hNorm,hCausal,L,hL,hN,hInv,hMin⟩ :=
    H.original_unit_null_actual_compact_minimal_normalized_causal_flow O K hK hV hT c h hOrbit
  exact ⟨φ,hCont,hNorm,hCausal,L,hL,hN,hInv,hMin,
    H.actual_minimal_boundary_horizon_trichotomy φ P hP hCont L hL hInv hMin
      (fun x _ => hBoundary x) (fun t ht x _ => hCausal t ht x)⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_cut_compact_null_limit_same_horizon_or_corner
