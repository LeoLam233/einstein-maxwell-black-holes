import TOD6_HORIZON_PHYSICAL_GRAPH_NAMED_COEFFICIENT_DATA
import TOD6_HORIZON_ACTUAL_DIVERGENCE_FLUX_INTEGRABLE
import TOD6_HORIZON_WEAK_SOURCE_RESTRICTED_BALL
import TOD6_HORIZON_ACTUAL_WEAK_STRONG_MINIMUM_R2

open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff
namespace EMClassification
noncomputable section

theorem horizon_actual_physical_graph_contact_on_ball
    (G : Cov2) (b w v : SpaceModel → ℝ) {Cv : NNReal} (hv : LipschitzWith Cv v)
    (hV : ∀ x, v x ∈ Icc 0 1) (h₀ : v 0 = 0)
    {r T W c₀ : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hW : 0 ≤ W) (hc : 0 < c₀)
    (hb : ContinuousOn b (closedBall 0 r)) (hw : ContinuousOn w (closedBall 0 r))
    (hEq : EqOn v (w-b) (closedBall 0 r))
    (hED : ∀ x ∈ closedBall (0:SpaceModel) r, fderiv ℝ v x = fderiv ℝ (w-b) x)
    (hBox : ∀ x ∈ closedBall (0:SpaceModel) r, b x ∈ Icc (-T) T ∧ w x ∈ Icc (-T) T)
    (hJets : ∀ x ∈ closedBall (0:SpaceModel) r, ∀ t ∈ Icc (-T) T,
      (∀ i j, ContDiffAt ℝ 1 (fun u => horizonPhysicalGraphA G x i u j) t) ∧
      ∀ i, ContDiffAt ℝ 1 (horizonPhysicalGraphC G x i) t)
    (hJet : ∀ p ∈ Icc (-T) T ×ˢ closedBall (0:SpaceModel) r,
      (∀ i j, ContDiffAt ℝ 1 (fun y : ℝ×SpaceModel => horizonPhysicalGraphA G y.2 i y.1 j) p) ∧
      ∀ i, ContDiffAt ℝ 1 (fun y : ℝ×SpaceModel => horizonPhysicalGraphC G y.2 i y.1) p) :
    let K := closedBall (0:SpaceModel) r
    let μ := (volume : Measure SpaceModel).restrict K
    let A := horizonPhysicalGraphA G
    let C := horizonPhysicalGraphC G
    let D := fun (f : SpaceModel → ℝ) x i => fderiv ℝ f x (horizonWrittenBasis i)
    (∀ i, ContinuousOn (fun x => D w x i) K) →
    (∀ x ∈ K, ∀ i, |D w x i| ≤ W) →
    (∀ i, ∀ᵐ x ∂μ, |D b x i| ≤ W) →
    (∀ᵐ x ∂μ, DifferentiableAt ℝ b x ∧ DifferentiableAt ℝ w x) →
    (∀ x ∈ K, ∀ a : SpaceModel, c₀*‖a‖^2 ≤
      ∑ i : Fin 3, (∑ j : Fin 3, A x i (b x) j*a j)*a i) →
    (∀ ψ : SpaceModel → ℝ, ContDiff ℝ ∞ ψ → (∀ x, 0 ≤ ψ x) → tsupport ψ ⊆ K →
       let F := fun (f : SpaceModel → ℝ) x =>
         ∑ i : Fin 3, ((∑ j : Fin 3, A x i (f x) j*D f x j)+C x i (f x))*D ψ x i
       (∫ x, F b x) ≤ 0 ∧ (∫ x, F w x) = 0) →
    b =ᶠ[𝓝 0] w := by
  dsimp only
  intro hdw hwB hbB hDiff hEll hSign
  let K := closedBall (0:SpaceModel) r
  let μ := (volume : Measure SpaceModel).restrict K
  let A := horizonPhysicalGraphA G
  let C := horizonPhysicalGraphC G
  let D := fun (f : SpaceModel → ℝ) x i => fderiv ℝ f x (horizonWrittenBasis i)
  let drift := horizonPhysicalGraphDrift G b w
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨hCTb,hTCb⟩ := horizon_physical_graph_trace_from_joint G b (K:=K) (T:=T)
    hb (fun x hx => (hBox x hx).1) hJet
  obtain ⟨hCTw,hTCw⟩ := horizon_physical_graph_trace_from_joint G w (K:=K) (T:=T)
    hw (fun x hx => (hBox x hx).2) hJet
  have hMDrift := horizon_physical_named_drift_aemeasurable G b w hK (T:=T) hBox hb hw hdw hJet
  obtain ⟨MB,hMB,hBb⟩ := horizon_physical_named_drift_bounded G b w hK (T:=T) (W:=W)
    hW hBox hwB hJet
  obtain ⟨MA,hMA,hMA'⟩ := horizon_finite_family_uniform_bound_on_compact
    (fun ij : Fin 3 × Fin 3 => fun x => A x ij.1 (b x) ij.2) hK
    (fun ij => hCTb ij.1 ij.2)
  have hAb (x : SpaceModel) (hx : x ∈ K) (i j : Fin 3) : |A x i (b x) j| ≤ MA :=
    hMA' (i,j) x hx
  have hDwB (i : Fin 3) : ∀ᵐ x ∂μ, |D w x i| ≤ W := by
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure SpaceModel)) hK.measurableSet] with x hx
    exact hwB x hx i
  have hRaw := horizon_graph_pair_to_extended_gap_weak G b w v hr hW hEq hED hBox hJets
    hCTb hTCb hCTw hTCw hDiff hbB hDwB hSign
  let A₀ := fun x i j => A x i (b x) j
  let q := fun i x => (∑ j : Fin 3, A₀ x i j*D v x j)+drift x i*v x
  have hQ : ∀ i, IntegrableOn (q i) K volume :=
    horizon_actual_divergence_flux_integrable_on_compact A₀ drift v hv hK
      (fun x => by rw [abs_of_nonneg (hV x).1]; exact (hV x).2) hMB hCTb hMDrift hBb
  let h := r/4
  have hHp : 0 < h := by dsimp [h]; positivity
  have hR : 2*h < r := by dsimp [h]; linarith
  have hSub : closedBall (0:SpaceModel) (2*h) ⊆ K := closedBall_subset_closedBall hR.le
  let ν := (volume : Measure SpaceModel).restrict (closedBall (0:SpaceModel) (2*h))
  have hAC : ν ≪ μ := Measure.absolutelyContinuous_of_le (Measure.restrict_mono hSub le_rfl)
  have hN : ∀ᵐ x ∂ν, x ∈ K := by
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure SpaceModel)) measurableSet_closedBall]
      with x hx
    exact hSub hx
  have hL := horizon_weak_source_accepts_lipschitz_from_restricted_ball horizonWrittenBasis q
    (fun _ => 0) hR hQ (integrable_zero _ _ _) (by
      intro ψ hψ hP hS
      have hh := hRaw ψ hψ hP (hS.trans ball_subset_closedBall)
      simpa only [zero_mul,add_zero,q,A₀,D,drift,horizonPhysicalGraphDrift] using hh)
  have hLocal := horizon_actual_nonnegative_weak_zero_on_smaller_ball A₀ drift
    (fun _ _ => 0) (fun _ => 0) v hv hV h₀ hHp (by dsimp [h]; linarith)
    hc hMA hMB (show 0 ≤ (0:ℝ) by rfl) (show 0 ≤ (0:ℝ) by rfl)
  have hZero : EqOn v 0 (ball (0:SpaceModel) (h/4)) := by
    apply hLocal
    · exact fun i j => ((hCTb i j).aestronglyMeasurable hK.measurableSet).mono_ac hAC
    · exact fun i => (hMDrift i).mono_ac hAC
    · exact fun _ => aestronglyMeasurable_const
    · exact aestronglyMeasurable_const
    · exact hN.mono (fun x hx => hAb x hx)
    · exact hN.mono (fun x hx => hBb x hx)
    · exact Eventually.of_forall (fun _ _ => by simp)
    · exact Eventually.of_forall (fun _ => by simp)
    · exact hN.mono (fun x hx => hEll x hx)
    · intro f L hLf hf hs
      simpa only [q,D,zero_mul,Finset.sum_const_zero,add_zero] using hL f L hLf hf hs
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (show 0 < h/4 by positivity))] with x hx
  have hxK : x ∈ K := (closedBall_subset_closedBall (show h/4 ≤ r by dsimp [h]; linarith))
    (ball_subset_closedBall hx)
  exact (sub_eq_zero.mp ((hEq hxK).symm.trans (hZero hx))).symm

end
end EMClassification
#print axioms EMClassification.horizon_actual_physical_graph_contact_on_ball
