import TOD6_HORIZON_GENERATOR_ACTUAL_SECTION_RELATIVELY_CLOSED
import TOD6_HORIZON_GENERATOR_BEGIN_ACTUAL_LOCAL_LIFT

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S B : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [NormedAddCommGroup B]

/-- Launch the infinite-branch trajectory on the very same physical
    slice component approaching its edge point. The sign is read from
    the actual local inverse, and the central ray is already forbidden. -/
theorem ClassificationInput.actual_infinite_branch_slice_launch
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior)
    (e : OpenPartialHomeomorph (ℝ × (B × ℝ)) M)
    (s₀ rb rr : ℝ) (hr : 0 < rb) (hb : 0 < rr)
    (hq₀ : (s₀,0,0) ∈ e.source)
    (hp : e (s₀,0,0) ∈ closure (Subtype.val '' H.actualExteriorSectionComponent x))
    (hSide : ∀ q ∈ e.source, ‖q.2.1‖ < rb/2 → |q.2.2| < rr/2 →
      (e q ∈ H.outside ↔ 0 < q.2.2))
    (hNo : ∀ q ∈ e.source, q.2.1 = 0 → 0 < q.2.2 → q.2.2 < rr/2 →
      e q ∉ Subtype.val '' H.actualExteriorSectionComponent x) :
    ∃ q ∈ e.source, e q ∈ Subtype.val '' H.actualExteriorSectionComponent x ∧
      0 < ‖q.2.1‖ ∧ ‖q.2.1‖ < rb/2 ∧ 0 < q.2.2 ∧ q.2.2 < rr/2 := by
  let U : Set (ℝ × (B × ℝ)) := {q | ‖q.2.1‖ < rb/2 ∧ |q.2.2| < rr/2}
  have hU : IsOpen U :=
    (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
    (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const)
  have hqU : (s₀,0,0) ∈ U := by
    change ‖(0:B)‖ < rb/2 ∧ |(0:ℝ)| < rr/2
    simp only [norm_zero,abs_zero]
    exact ⟨half_pos hr,half_pos hb⟩
  have hT := e.open_target.mem_nhds (e.map_source hq₀)
  have hc : ContinuousAt e.symm (e (s₀,0,0)) := e.continuousOn_symm.continuousAt hT
  have hP : U ∈ 𝓝 (e.symm (e (s₀,0,0))) := by rw [e.left_inv hq₀]; exact hU.mem_nhds hqU
  obtain ⟨p,hpU,hpA⟩ := mem_closure_iff_nhds.mp hp _
    (inter_mem hT (hc.preimage_mem_nhds hP))
  let q := e.symm p
  have hq : q ∈ e.source := e.map_target hpU.1
  have hEq : e q = p := e.right_inv hpU.1
  have hqU' : q ∈ U := hpU.2
  have hOut : e q ∈ H.outside := by
    rw [hEq]
    obtain ⟨z,_,rfl⟩ := hpA
    exact z.property
  have hRad := (hSide q hq hqU'.1 hqU'.2).mp hOut
  have hr2 := (le_abs_self _).trans_lt hqU'.2
  have heqA : e q ∈ Subtype.val '' H.actualExteriorSectionComponent x := hEq.symm ▸ hpA
  have hn : q.2.1 ≠ 0 := fun hz => hNo q hq hz hRad hr2 heqA
  exact ⟨q,hq,heqA,norm_pos_iff.mpr hn,hqU'.1,hRad,hr2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_infinite_branch_slice_launch