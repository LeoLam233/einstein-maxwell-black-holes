import TOD6_OTHER_END_ACTUAL_THE_WHOLE_ORTHONORMAL_COMPLEMENT_OVER_A_COMPACT_SET_OF_TRUE_MARKED_NULL_PHASES_IS_COMPACT_IN_AN_ORIGINAL_CHART_EVEN_WHEN_THE_BASE_PROJECTION_REPEATS_R3
import TOD6_HORIZON_ACTUAL_GENUINE_PHASE_LOCAL_CONTINUITY_R2
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

private theorem other_end_actual_native_phase_eq_of_eq_raw {N:Type*} (z w:OriginalHorizonPhase N) (h:z.raw=w.raw) : z=w := by
  cases z
  cases w
  exact congrArg OriginalHorizonPhase.mk h

def ClassificationInput.originalMarkedTwoScreenFiber
    (H:ClassificationInput (M:=M) (S:=S)) (b:M) (k W:TVec b) : Set (OriginalHorizonPhase M×OriginalHorizonPhase M) :=
  {q | q.1.raw.1=b ∧ q.2.raw.1=b ∧ H.g b W q.1.raw.2=0 ∧ H.g b W q.2.raw.2=0 ∧
    H.g b k q.1.raw.2=0 ∧ H.g b k q.2.raw.2=0 ∧ H.g b q.1.raw.2 q.1.raw.2=1 ∧
    H.g b q.2.raw.2 q.2.raw.2=1 ∧ H.g b q.1.raw.2 q.2.raw.2=0}

theorem ClassificationInput.other_end_actual_the_whole_original_pair_of_physical_marked_screen_vectors_is_a_compact_chart_image
    (H:ClassificationInput (M:=M) (S:=S)) {P:Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
    (p:M) (b:P→M) (hb:Continuous b) (hp:∀ y,b y∈(extChartAt STModel p).source)
    (k W:(y:P)→TVec (b y)) (hk:Continuous (fun y:P => chartForward p (b y) (k y)))
    (hW:Continuous (fun y:P => chartForward p (b y) (W y)))
    (hn:∀ y,H.g (b y) (k y) (k y)=0) (hd:∀ y,H.g (b y) (W y) (k y)≠0) :
    let T:=(fun z:P×(OriginalHorizonPhase M×OriginalHorizonPhase M) =>
      z.2∈H.originalMarkedTwoScreenFiber (b z.1) (k z.1) (W z.1))
    IsCompact {z | T z} ∧ ∀ y:P,(H.originalMarkedTwoScreenFiber (b y) (k y) (W y)).Nonempty := by
  dsimp only
  let e:=extChartAt STModel p
  let B:=fun y:P => chartB (coordTensor H.g p) (e (b y))
  let K:=fun y:P => chartForward p (b y) (k y)
  let V:=fun y:P => chartForward p (b y) (W y)
  let D:=fun y:P => B y (V y) (K y)
  let lam:=fun y:P => (D y)⁻¹ • (B y (V y))
  let F:=horizonGeneratorOrthonormalFrameSet (univ:Set P) (fun q => lam q.1 q.2)
    (fun q => B q.1 (K q.1) q.2) (fun y u v => B y u v)
  have hF : IsCompact F ∧ ∀ y:P,∃ u v:SpaceTimeModel,(y,u,v)∈F :=
    H.other_end_actual_entire_screen_frame_fiber_over_a_compact_marked_phase_chart_is_compact p b hb hp k W hk hW hn hd
  let f:=fun (y:P) (u:SpaceTimeModel) => (⟨(b y,chartBackward p (b y) u)⟩:OriginalHorizonPhase M)
  let out:=fun z:P×SpaceTimeModel×SpaceTimeModel => (z.1,f z.1 z.2.1,f z.1 z.2.2)
  let T:=fun z:P×(OriginalHorizonPhase M×OriginalHorizonPhase M) => z.2∈H.originalMarkedTwoScreenFiber (b z.1) (k z.1) (W z.1)
  have he : Continuous (fun y:P => e (b y)) := continuous_iff_continuousAt.mpr (fun y =>
    ((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds (hp y))).comp (f:=b) hb.continuousAt)
  have hOne (y:P) (u:SpaceTimeModel) : f y u=originalHorizonPhaseChartWrite p ⟨(e (b y),u),e.map_source (hp y)⟩ := by
    apply other_end_actual_native_phase_eq_of_eq_raw
    change (b y,chartBackward p (b y) u)=((e.symm (e (b y))),_)
    apply Prod.ext (e.left_inv (hp y)).symm
    rfl
  have hCont (U:P×SpaceTimeModel×SpaceTimeModel→SpaceTimeModel) (hU:Continuous U) :
      Continuous (fun z:P×SpaceTimeModel×SpaceTimeModel => f z.1 (U z)) := by
    let φ:=fun z:P×SpaceTimeModel×SpaceTimeModel => (⟨(e (b z.1),U z),e.map_source (hp z.1)⟩ :
      {w:GeodesicState // w.1∈e.target})
    have hc : Continuous φ := ((he.comp continuous_fst).prodMk hU).subtype_mk _
    have hw := (original_horizon_phase_chart_write_continuous p).comp hc
    exact hw.congr (fun z => (hOne z.1 (U z)).symm)
  have ho : Continuous out := continuous_fst.prodMk ((hCont _ continuous_snd.fst).prodMk (hCont _ continuous_snd.snd))
  have hRaw (y:P) (u v:SpaceTimeModel) : B y u v=H.g (b y) (chartBackward p (b y) u) (chartBackward p (b y) v) := by
    change chartB (coordTensor H.g p) (e (b y)) u v=_
    rw [chartB_read_at_source H.g p (b y) (hp y)]
  have hK (y:P) (u:SpaceTimeModel) : B y (K y) u=H.g (b y) (k y) (chartBackward p (b y) u) := by
    rw [hRaw,show chartBackward p (b y) (K y)=k y from chartBackward_forward p (b y) (hp y) _]
  have hV (y:P) (u:SpaceTimeModel) : B y (V y) u=H.g (b y) (W y) (chartBackward p (b y) u) := by
    rw [hRaw,show chartBackward p (b y) (V y)=W y from chartBackward_forward p (b y) (hp y) _]
  have hDn (y:P) : D y≠0 := by
    change B y (V y) (K y)≠0
    rw [hV,show chartBackward p (b y) (K y)=k y from chartBackward_forward p (b y) (hp y) _]
    exact hd y
  have hLam (y:P) (u:SpaceTimeModel) : lam y u=0 ↔ H.g (b y) (W y) (chartBackward p (b y) u)=0 := by
    change (D y)⁻¹*(B y (V y) u)=0 ↔ _
    rw [hV,mul_eq_zero]
    simp only [inv_eq_zero,hDn y,false_or]
  have hIff (y:P) (u v:SpaceTimeModel) : (y,u,v)∈F ↔ T (out (y,u,v)) := by
    change (y∈(univ:Set P) ∧ lam y u=0 ∧ lam y v=0 ∧ B y (K y) u=0 ∧ B y (K y) v=0 ∧
      B y u u=1 ∧ B y v v=1 ∧ B y u v=0) ↔ (b y=b y ∧ b y=b y ∧ _)
    simp only [mem_univ,true_and,hLam,hK,hRaw,f,out]
  have hEq : out '' F={z|T z} := by
    ext z
    constructor
    · rintro ⟨⟨y,u,v⟩,hf,rfl⟩
      exact (hIff y u v).mp hf
    · rcases z with ⟨y,⟨⟨q,u⟩⟩,⟨⟨r,v⟩⟩⟩
      intro hz
      have hq : q=b y := hz.1
      have hr : r=b y := hz.2.1
      subst q
      subst r
      let u':=chartForward p (b y) u
      let v':=chartForward p (b y) v
      have hu : f y u'=⟨(b y,u)⟩ := by
        apply other_end_actual_native_phase_eq_of_eq_raw
        exact Prod.ext rfl (chartBackward_forward p (b y) (hp y) u)
      have hv : f y v'=⟨(b y,v)⟩ := by
        apply other_end_actual_native_phase_eq_of_eq_raw
        exact Prod.ext rfl (chartBackward_forward p (b y) (hp y) v)
      have hout : out (y,u',v')=(y,(⟨(b y,u)⟩,⟨(b y,v)⟩)) := Prod.ext rfl (Prod.ext hu hv)
      exact ⟨(y,u',v'),(hIff y u' v').mpr (hout.symm ▸ hz),hout⟩
  refine ⟨hEq ▸ hF.1.image ho,?_⟩
  intro y
  obtain ⟨u,v,hu⟩:=hF.2 y
  exact ⟨((out (y,u,v)).2),(hIff y u v).mp hu⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_the_whole_original_pair_of_physical_marked_screen_vectors_is_a_compact_chart_image
