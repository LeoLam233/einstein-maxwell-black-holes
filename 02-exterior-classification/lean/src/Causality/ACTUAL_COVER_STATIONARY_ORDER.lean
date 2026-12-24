import CAUSAL_ACTUAL_COVER_PUSHUP
import DOC_ACTUAL_ORIGINAL_FAR_ARRIVAL_POSITIVE

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside)

/-- Stationarity preserves the full nonzero future cone. For a null
vector its pushed squared norm does not detect vanishing; instead use
its pairing with the pushed reference time vector. -/
theorem stationary_futureCausal (t : ℝ) (x : M) (w : TVec x)
    (hw : FutureCausal H.g H.timeDirection x w) :
    FutureCausal H.g H.timeDirection (H.flow.eval t x)
      (mfderiv STModel STModel (H.flow.eval t) x w) := by
  let F := H.flow
  let g := H.g
  let V := H.timeDirection
  let J := fun s => mfderiv STModel STModel (F.eval s) x
  let P := fun s => g (F.eval s x) (J s w) (V (F.eval s x))
  have h (s : ℝ) : g (F.eval s x) (J s w) (J s w) ≤ 0 :=
    le_of_eq_of_le ((H.metric_stationary s).2 x w w).symm hw.1
  have hn (s : ℝ) : J s w ≠ 0 := by
    intro he
    have ht : g (F.eval s x) (J s w) (J s (V x)) < 0 :=
      lt_of_eq_of_lt ((H.metric_stationary s).2 x w (V x)).symm hw.2
    rw [he,map_zero,zero_apply] at ht
    exact lt_irrefl _ ht
  have hne (s : ℝ) : P s ≠ 0 := fun he => (not_le_of_gt (H.timelike_direction _))
    (actualLorentz_causalPerp_nonnegative g H.lorentz _ _ _ (hn s) (h s) he)
  have hzero : P 0 < 0 := by
    have hf0 : F.eval 0 = id := funext F.zero
    unfold P J
    rw [hf0,mfderiv_id]
    exact hw.2
  have hc : Continuous P :=
    stationary_true_metric_pairing_continuous g H.g_smooth V H.direction_continuous F
      H.flow_smooth H.metric_stationary x w
  exact ⟨h t,realPairing_stays_negative P hc hne hzero t⟩

theorem actualCover_stationary_piece (t : ℝ) :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    let K := ActualCoverProjectedPiece H.g H.timeDirection H.outside (actualPathClassProjection x0)
    ∀ ⦃a b⦄, K a b → K (H.actualCoverOrbitEval x0 t a) (H.actualCoverOrbitEval x0 t b) := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  dsimp only
  intro a b h
  obtain ⟨c,d,h0,h1,hd,he,hc,hv⟩ := h
  let ψ := H.flow.eval t
  let Ψ := H.actualCoverOrbitEval x0 t
  have hΨ : Continuous Ψ :=
    (H.actualCoverOrbitEval_continuous x0).comp (continuous_const.prodMk continuous_id)
  have hψ : Continuous ψ := (H.metric_stationary t).1.continuous
  have hψd (x : M) : MDifferentiableAt STModel STModel ψ x :=
    (H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp)
  refine ⟨ψ ∘ c,Ψ ∘ d,congrArg Ψ h0,congrArg Ψ h1,hΨ.comp_continuousOn hd,
    fun _ hr => congrArg ψ (he hr),hψ.comp_continuousOn hc,?_⟩
  intro s hs
  obtain ⟨hds,hf⟩ := hv s hs
  refine ⟨(hψd _).comp s hds,?_⟩
  have hvs : velocity (ψ ∘ c) s = mfderiv STModel STModel ψ (c s) (velocity c s) := by
    unfold velocity
    exact congrArg (fun L : TangentSpace RModel s →L[ℝ] TVec (ψ (c s)) =>
      L (show TangentSpace RModel s from (1 : ℝ))) (mfderiv_comp s (hψd (c s)) hds)
  rw [hvs]
  exact H.stationary_futureCausal t _ _ hf

theorem actualCover_stationary_reach (t : ℝ) :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    let K := ActualCoverProjectedReach H.g H.timeDirection H.outside (actualPathClassProjection x0)
    ∀ ⦃a b⦄, K a b → K (H.actualCoverOrbitEval x0 t a) (H.actualCoverOrbitEval x0 t b) := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  dsimp only
  intro a b h
  change Relation.ReflTransGen
    (ActualCoverProjectedPiece H.g H.timeDirection H.outside (actualPathClassProjection x0)) a b at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih => exact Relation.ReflTransGen.tail ih (H.actualCover_stationary_piece x0 t e)

theorem actualCover_stationary_strict_piece (t : ℝ) :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    let K := ActualCoverProjectedTimelikePiece H.g H.timeDirection H.outside (actualPathClassProjection x0)
    ∀ ⦃a b⦄, K a b → K (H.actualCoverOrbitEval x0 t a) (H.actualCoverOrbitEval x0 t b) := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  dsimp only
  intro a b h
  obtain ⟨c,d,h0,h1,hd,he,hc,hv⟩ := h
  let ψ := H.flow.eval t
  let Ψ := H.actualCoverOrbitEval x0 t
  have hΨ : Continuous Ψ :=
    (H.actualCoverOrbitEval_continuous x0).comp (continuous_const.prodMk continuous_id)
  have hψ : Continuous ψ := (H.metric_stationary t).1.continuous
  have hψd (x : M) : MDifferentiableAt STModel STModel ψ x :=
    (H.metric_stationary t).1.contMDiffAt.mdifferentiableAt (by simp)
  refine ⟨ψ ∘ c,Ψ ∘ d,congrArg Ψ h0,congrArg Ψ h1,hΨ.comp_continuousOn hd,
    fun _ hr => congrArg ψ (he hr),hψ.comp_continuousOn hc,?_⟩
  intro s hs
  obtain ⟨hds,hf⟩ := hv s hs
  refine ⟨(hψd _).comp s hds,?_⟩
  have hvs : velocity (ψ ∘ c) s = mfderiv STModel STModel ψ (c s) (velocity c s) := by
    unfold velocity
    exact congrArg (fun L : TangentSpace RModel s →L[ℝ] TVec (ψ (c s)) =>
      L (show TangentSpace RModel s from (1 : ℝ))) (mfderiv_comp s (hψd (c s)) hds)
  rw [hvs]
  exact H.stationary_futureTimelike t _ _ hf

theorem actualCover_stationary_strict (t : ℝ) :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    let K := ActualCoverProjectedChronological H.g H.timeDirection H.outside (actualPathClassProjection x0)
    ∀ ⦃a b⦄, K a b → K (H.actualCoverOrbitEval x0 t a) (H.actualCoverOrbitEval x0 t b) := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  dsimp only
  intro a b h
  change Relation.TransGen
    (ActualCoverProjectedTimelikePiece H.g H.timeDirection H.outside (actualPathClassProjection x0)) a b at h
  induction h with
  | single e => exact Relation.TransGen.single (H.actualCover_stationary_strict_piece x0 t e)
  | tail _ e ih => exact Relation.TransGen.tail ih (H.actualCover_stationary_strict_piece x0 t e)

theorem actualCover_line_strict (y : actualPathClassCover x0)
    (hy : (actualPathClassProjection x0 y).val ∈ endTail H.selectedEnd.ι H.R)
    {a b : ℝ} (hab : a < b) :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    ActualCoverProjectedChronological H.g H.timeDirection H.outside (actualPathClassProjection x0)
      (H.actualCoverOrbitEval x0 a y) (H.actualCoverOrbitEval x0 b y) := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  let x := (actualPathClassProjection x0 y).val
  let φ := H.flow
  let g := H.g
  let V := H.timeDirection
  let generated := H.complete_generator
  have timelikeLine := H.futureGeneratorOnOriginalTailOrbit hy
  let c : ℝ → M := fun s => φ.eval s x
  let α := positiveAffineCut a b
  obtain ⟨smooth, hvel⟩ := generated x
  have hc : Continuous c := smooth.continuous
  have hα : Continuous α := by unfold α positiveAffineCut; fun_prop
  let d := fun t => H.actualCoverOrbitEval x0 t y
  have hd : Continuous d := (H.actualCoverOrbitEval_continuous x0).comp
    (continuous_id.prodMk continuous_const)
  apply Relation.TransGen.single
  refine ⟨c ∘ α,d ∘ α, ?_, ?_,(hd.comp hα).continuousOn,fun _ _ => rfl,(hc.comp hα).continuousOn, ?_⟩
  · exact congrArg d (show a+(b-a)*0=a by ring)
  · exact congrArg d (show a+(b-a)*1=b by ring)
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


end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.stationary_futureCausal
#print axioms EMClassification.ClassificationInput.actualCover_stationary_piece
#print axioms EMClassification.ClassificationInput.actualCover_stationary_strict_piece
#print axioms EMClassification.ClassificationInput.actualCover_stationary_reach
#print axioms EMClassification.ClassificationInput.actualCover_stationary_strict
#print axioms EMClassification.ClassificationInput.actualCover_line_strict
