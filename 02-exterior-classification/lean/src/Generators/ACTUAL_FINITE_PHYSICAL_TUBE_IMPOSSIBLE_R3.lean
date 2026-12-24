import TOD6_HORIZON_GENERATOR_ACTUAL_FINITE_STRICT_ESCAPE_PATH
import TOD6_HORIZON_GENERATOR_ACTUAL_FINITE_ORIGINAL_PARAMETER_WALLS_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_TUBE_EXTENSION_CLIP

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S B : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [T2Space M] [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
local notation "Q" => (ℝ × (B × ℝ))

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Finite-affine branch of the original physical tube. The witnesses
of causal communication, small launch and both half-widths are
produced here. The remaining chart receipts are exactly the pulled
timelike inequality and the cofinal auxiliary speed bound. -/
theorem original_finite_affine_physical_tube_impossible
    (x : SpaceModel) (hx : H.R < ‖x‖)
    (κ : ℝ → ℝ) (hκ : Continuous κ)
    (K C c T rb rr : ℝ) (hK : 0 ≤ K) (hκBound : ∀ s ≥ (0:ℝ), κ s ≤ K)
    (hC : 0 ≤ C) (hc : 0 < c) (hT : 0 < T) (hb : 0 < rb) (hr : 0 < rr)
    (hClock : ∀ s ≥ (0:ℝ), horizonGeneratorAffineClock κ s ≤ T)
    (Ψ : Q → M)
    (hΨ : ContinuousOn Ψ {q | ‖q.2.1‖ ≤ rb ∧ q.2.2 ∈ Icc (-rr) rr})
    (hSheet : ∀ q : Q, ‖q.2.1‖ < rb → q.2.2 = 0 → Ψ q ∉ H.outside)
    (hLine : ∀ q ∈ horizonGeneratorPositiveTube B rb rr, ∀ s : ℝ,
       Ψ q ≠ H.flow.eval s (H.selectedEnd.ι x))
    (hIn : MapsTo Ψ (horizonGeneratorPositiveTube B rb rr) H.outside) :
    let Y := horizonGeneratorPositiveTube B rb rr
    let F : Y → M := Ψ ∘ Subtype.val
    (∀ q : Y, ∃ e : OpenPartialHomeomorph Y M, q ∈ e.source ∧ EqOn e F e.source) →
    (∀ {p q : H.outside} (P : H.OriginalPiecewiseStrictPath p q) {a : ℝ}
        (f : ℝ → Y), a ∈ Ioc (0:ℝ) 1 → ContinuousOn f (Ico 0 a) →
        EqOn (F ∘ f) P.c (Ico 0 a) →
        ∃ dS dr : ℝ → ℝ, ∃ dβ : ℝ → B,
        ∀ s ∈ Ioo 0 a, s ∉ P.joints →
          let S := fun t => (f t).val.1
          let r := fun t => (f t).val.2.2
          let β := fun t => (f t).val.2.1
          let P₀ := horizonGeneratorAffineFactor κ (S s)
          let ζ := (P₀*dS s)⁻¹
          let u := r s/P₀
          HasDerivAt S (dS s) s ∧ HasDerivAt r (dr s) s ∧ HasDerivAt β (dβ s) s ∧ 0 < dS s ∧
          (dr s*ζ-κ (S s)*u)/P₀ ≤ C*u^2-c*‖ζ • dβ s‖^2) →
    (∀ {p q : H.outside} (P : H.OriginalPiecewiseStrictPath p q) {a : ℝ}
        (f : ℝ → Y), a ∈ Ioc (0:ℝ) 1 → ContinuousOn f (Ico 0 a) →
        EqOn (F ∘ f) P.c (Ico 0 a) →
        ∃ L : Ico (0:ℝ) a → ℝ, ∃ L₀ A : ℝ, 0 ≤ A ∧
          (let l : Filter (Ico (0:ℝ) a) := comap Subtype.val (𝓝[Ico (0:ℝ) a] a)
           Tendsto L l (𝓝 L₀) ∧
           ∃ J ∈ l, ∀ s ∈ J, ∀ s' ∈ J, dist (f s.val).val (f s'.val).val ≤ A*|L s-L s'|)) →
    False := by
  dsimp only
  intro hLocal hJet hLen
  let Y := horizonGeneratorPositiveTube B rb rr
  let F : Y → M := Ψ ∘ Subtype.val
  obtain ⟨φ,hφ,hφRead⟩ := horizon_tube_continuous_extension_within_widths Ψ hb hr.le hΨ
  have hFix (q : Y) : φ q.val = Ψ q.val := hφRead
    ⟨q.property.1.le,(neg_nonpos.mpr hr.le).trans q.property.2.1.le,q.property.2.2.le⟩
  obtain ⟨r₀,hr₀,hrHalf,hWall⟩ :=
    horizon_generator_piecewise_original_parameter_all_wall_prices (B:=B) κ hκ K C c T rb rr
      hK hκBound hC hc hT hb hr hClock
  let a₀ : Y := ⟨(0,(0,r₀)),by
    exact ⟨by simpa only [norm_zero] using hb,hr₀,hrHalf.trans (half_lt_self hr)⟩⟩
  let p : H.outside := ⟨F a₀,hIn a₀.property⟩
  obtain ⟨_,_,_,hCom⟩ := H.horizon_finite_branch_original_strict_escape_path x hx
  obtain ⟨q,t,ht,⟨P⟩⟩ := hCom p
  have hS' (y : Q) (hy : ‖y.2.1‖ < rb) (hr₀' : y.2.2 = 0) : φ y ∉ H.outside := by
    rw [hφRead (show y ∈ {q : Q | ‖q.2.1‖ ≤ rb ∧ q.2.2 ∈ Icc (-rr) rr} from
      ⟨hy.le,by rw [hr₀']; exact ⟨neg_nonpos.mpr hr.le,hr.le⟩⟩)]
    exact hSheet y hy hr₀'
  have hSep (y : Q) (hy : y ∈ Y) : φ y ≠ P.c 1 := by
    rw [hFix ⟨y,hy⟩,P.finish,ht]
    exact hLine y hy t
  apply horizon_generator_actual_finite_affine_tube_tail_contradiction φ hφ
    P.c P.continuousOn rb rr hb hr H.outside P.inDOC hS' hSep
  · intro y
    obtain ⟨e,hy,he⟩ := hLocal y
    refine ⟨e,hy,fun z hz => (he hz).trans (hFix z).symm⟩
  · exact (hFix a₀).trans P.start.symm
  · intro a ha f hf hfa hfMap
    have hEq : EqOn (F ∘ f) P.c (Ico 0 a) := by
      intro s hs
      exact (hFix (f s)).symm.trans (hfMap hs)
    obtain ⟨L,L₀,A,hA,hL,hLL⟩ := hLen P f ha hf hEq
    obtain ⟨dS,dr,dβ,hD⟩ := hJet P f ha hf hEq
    let S := fun s => (f s).val.1
    let r := fun s => (f s).val.2.2
    let β := fun s => (f s).val.2.1
    have hS₀ : S 0 = 0 := congrArg (fun y : Y => y.val.1) hfa
    have hr₀' : r 0 = r₀ := congrArg (fun y : Y => y.val.2.2) hfa
    have hβ₀ : β 0 = 0 := congrArg (fun y : Y => y.val.2.1) hfa
    have hEvery (s : Ico (0:ℝ) a) :
        ‖(f s.val).val.2.1‖ ≤ rb/2 ∧ (f s.val).val.2.2 ∈ Icc 0 (rr/2) := by
      have hrf : 0 < r s.val := (f s.val).property.2.1
      rcases s.property.1.eq_or_lt with h|h
      · have hs : s.val = 0 := h.symm
        change ‖β s.val‖ ≤ rb/2 ∧ r s.val ∈ Icc 0 (rr/2)
        rw [hs,hβ₀,hr₀',norm_zero]
        exact ⟨(half_pos hb).le,hr₀.le,hrHalf.le⟩
      · have hDom : Icc (0:ℝ) s.val ⊆ Ico 0 a := fun z hz =>
          ⟨hz.1,hz.2.trans_lt s.property.2⟩
        have hsub : ContinuousOn (Subtype.val ∘ f : ℝ → Q) (Icc 0 s.val) :=
          continuous_subtype_val.comp_continuousOn (hf.mono hDom)
        have hDn (u : ℝ) (hu : u ∈ Ioo (0:ℝ) s.val) (hJ : u ∉ P.joints) :=
          hD u ⟨hu.1,hu.2.trans s.property.2⟩ hJ
        have hW := hWall P.joints S dS r dr β dβ s.val h hS₀ hr₀' hβ₀
          hsub.fst hsub.snd.snd hsub.snd.fst (fun z _ => (f z).property.2.1)
          (fun u hu hJ => ⟨(hDn u hu hJ).1,(hDn u hu hJ).2.1,
            (hDn u hu hJ).2.2.1,(hDn u hu hJ).2.2.2.1⟩)
          (fun u hu hJ => (hDn u hu hJ).2.2.2.2)
        exact ⟨hW.1.le,hrf.le,hW.2.le⟩
    exact ⟨L,L₀,A,hA,hL,hLL,Eventually.of_forall (fun s => (hEvery s).1),
      Eventually.of_forall (fun s => (hEvery s).2)⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_finite_affine_physical_tube_impossible