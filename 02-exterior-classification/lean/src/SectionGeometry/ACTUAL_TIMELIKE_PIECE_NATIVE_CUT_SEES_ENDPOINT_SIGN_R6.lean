import TOD4_S1_ACTUAL_TIMELIKE_CUT_CLOCK_CROSSES_WITH_ONLY_INTERIOR_VELOCITY_R3
import CHRONOLOGY_PHYSICAL_CHART_BRIDGE_R4
import TOD4_S1_ACTUAL_PHYSICAL_CUT_NATIVE_ROOM_OVERLAP_R4

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The sign on the original cut is read along the actual
TimelikePiece, including at its C⁰ join endpoints. Only the
interior derivatives required by TimelikePiece are used. -/
theorem ClassificationInput.actualS1_actual_original_timelike_piece_local_cut_clock_crosses
    (H : ClassificationInput (M:=M) (S:=S))
    (I : ActualS1PhysicalCutRoom H.g H.timeDirection (range H.cut.inclusion))
    (c : ℝ→M) (C : ContinuousOn c (Icc (0:ℝ) 1))
    (T : ∀ s∈Ioo (0:ℝ) 1,MDifferentiableAt RModel STModel c s ∧
      FutureTimelike H.g H.timeDirection (c s) (velocity c s))
    (t : ℝ) (tc : t∈Icc (0:ℝ) 1) (Iu : c t∈I.U) (Su : c t∈range H.cut.inclusion) :
    (∀ᶠ s in 𝓝[<] t,s∈Icc (0:ℝ) 1→I.clock (c s)<0) ∧
    (∀ᶠ s in 𝓝[>] t,s∈Icc (0:ℝ) 1→0<I.clock (c s)) := by
  let d := extChartAt STModel I.a
  let ℓ := (Prod.fst : ℝ×SpaceModel→ℝ)∘I.e.symm
  let G := coordTensor H.g I.a
  let V := writtenTime H.timeDirection I.a
  obtain ⟨uS,up,_,_⟩ := I.jet (c t) Iu Su
  obtain ⟨B,bN,Bs⟩ := uS.contDiffOn (m:=1) (by simp) (by simp)
  let O := interior B∩d.target
  have Oo : IsOpen O := isOpen_interior.inter (isOpen_extChartAt_target I.a)
  have OT : d (c t)∈O := ⟨mem_interior_iff_mem_nhds.mpr bN,d.map_source (I.dom Iu)⟩
  have LS : ContDiffOn ℝ 1 ℓ O := Bs.mono (inter_subset_left.trans interior_subset)
  let chartCone := actualChartCone H.g H.g_smooth H.lorentz H.timeDirection H.direction_continuous
    H.timelike_direction I.a (inter_subset_right : O⊆d.target)
  have LC : ContinuousOn (fderiv ℝ ℓ) O := (LS.fderiv_of_isOpen Oo (m:=0) (by norm_num)).continuousOn
  have A := actualS1_original_conormal_stays_positive_on_nearby_true_future_directions G V
    O Oo (d (c t)) OT chartCone ((actualChartB_smooth H.g H.g_smooth I.a).continuousOn.mono inter_subset_right)
    (fderiv ℝ ℓ) LC up
  have Dt : ContinuousAt d (c t) :=
    (continuousOn_extChartAt I.a).continuousAt
      ((isOpen_extChartAt_source I.a).mem_nhds (I.dom Iu))
  have T' := (Dt.comp_continuousWithinAt (C t tc)).tendsto.eventually A
  have I' := (C t tc).tendsto.eventually (I.o.eventually_mem Iu)
  have all : ∀ᶠ s in 𝓝 t,s∈Icc (0:ℝ) 1→
      c s∈I.U ∧ d (c s)∈O ∧ ∀ u,ChartCausal G V (d (c s)) u→0<fderiv ℝ ℓ (d (c s)) u := by
    rw [←eventually_nhdsWithin_iff]
    filter_upwards [I',T'] with s X Y
    exact ⟨X,Y⟩
  apply actualS1_same_oriented_clock_crosses_using_only_interior_derivative
    (fun s=>I.clock (c s)) (0:ℝ) 1 t tc ?_ ((I.eq0 _ Iu).mp Su) ?_
  · filter_upwards [all] with s SS X
    have J := SS X
    have Dc : ContinuousAt d (c s) := (continuousOn_extChartAt I.a).continuousAt
      ((isOpen_extChartAt_source I.a).mem_nhds (I.dom J.1))
    have Lc : ContinuousAt ℓ (d (c s)) := (LS.contDiffAt (Oo.mem_nhds J.2.1)).continuousAt
    have Cd : ContinuousWithinAt (d∘c) (Icc (0:ℝ) 1) s := Dc.comp_continuousWithinAt (C s X)
    change ContinuousWithinAt (ℓ∘(d∘c)) (Icc (0:ℝ) 1) s
    exact Lc.tendsto.comp Cd.tendsto
  · filter_upwards [all] with s SS Y
    have J := SS (Ioo_subset_Icc_self Y)
    obtain ⟨md,ft⟩ := T s Y
    let w := chartForward I.a (c s) (velocity c s)
    have Q : HasDerivAt (d∘c) w s :=
      (chronologyActualForwardChartJet c I.a s md (I.dom J.1)).1
    have W : ChartTimelike G V (d (c s)) w := by
      apply (chartTimelike_iff H.g H.timeDirection I.a _ (d.map_source (I.dom J.1)) _).mpr
      change FutureTimelike H.g H.timeDirection (d.symm (d (c s))) _
      rw [d.left_inv (I.dom J.1)]
      change FutureTimelike H.g H.timeDirection (c s) (chartBackward I.a (c s) w)
      rwa [chartBackward_forward I.a _ (I.dom J.1)]
    have A := J.2.2 w ⟨W.1.le,W.2⟩
    have Hℓ : HasFDerivAt ℓ (fderiv ℝ ℓ (d (c s))) (d (c s)) :=
      ((LS.contDiffAt (Oo.mem_nhds J.2.1)).differentiableAt one_ne_zero).hasFDerivAt
    refine ⟨_,A,?_⟩
    change HasDerivAt (ℓ∘(d∘c)) (fderiv ℝ ℓ (d (c s)) w) s
    exact Hℓ.comp_hasDerivAt s Q

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_actual_original_timelike_piece_local_cut_clock_crosses