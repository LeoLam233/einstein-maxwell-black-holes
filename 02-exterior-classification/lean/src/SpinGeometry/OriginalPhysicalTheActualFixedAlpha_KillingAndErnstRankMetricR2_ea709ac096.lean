import C30RSeatSpin.OriginalPhysicalTheActualFixedAlphaAmbientTurnHasItsTrueSmoothInverseAndWritesTheSameFinalGraphGermR2
import C30RSeatSpin.OriginalPhysicalTheSameActualFixedAlphaGraphPaysItsIntrinsicScalarFromItsClockFreeWrittenMetricAndThirdHeightJetsR2

/-! Moving to the fixed final angular coordinate is a genuine
four-dimensional change of coordinates, not a new tangent observer.
On its actual open rooms the old curved writer and the new one
carry the same physical Killing vector and the same ADM Ernst
scalar. Their corresponding clock-free rank metrics are literal
coordinate pullbacks, also on the whole ambient open room. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix Tod4 RestHarmonic Recovery C30RSeatEnds StationaryRicci ChartCovariance
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

local notation "X" => SpaceTimeModel

private theorem the_native_four_slot_coordinate_pull_is_evaluation_on_its_actual_jacobian_columns
    (G : Cov2) (f : X→X) (x : X) (hf : DifferentiableAt ℝ f x) (i j : Ix4) :
    actualCoordinatePull f G x i j=
      chartB G (f x) (fderiv ℝ f x (eAxis i)) (fderiv ℝ f x (eAxis j)) := by
  unfold actualCoordinatePull
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply,Matrix.transpose_apply,actual_axis_jacobian f x hf,Finset.sum_mul]
  rw [chartB_eval,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

set_option maxHeartbeats 3100000 in
theorem the_same_true_inverse_native_phase_change_transports_the_original_Killing_column_and_the_clock_free_rank_metric_on_its_own_room
    (D : RestActualOriginalPhysicalEndReceipt H τ)
    (write : X→M) (oldT : X→X) (f back : X→X) (O V : Set X)
    (Vo : IsOpen V) (ff : ContDiffOn ℝ ∞ f O) (fo : IsOpen O)
    (bb : ContDiffOn ℝ ∞ back V) (fV : MapsTo f O V) (bO : MapsTo back V O)
    (left : LeftInvOn back f O) (right : LeftInvOn f back V)
    (ws : ContMDiffOn NativeSpaceTimeModel STModel ∞ write V)
    (tv : ∀y∈V,mfderiv NativeSpaceTimeModel STModel write y (oldT y)=D.a⁻¹ • H.T (write y)) :
    let u₀ := fun z=>(1-knActualRawPhysicalMarkedErnst H D (write z))/2
    let oldG := actualOriginalEndClockFreeWrittenAmbient (restMassActualNativeSpacetimeTensorPull write H.g) oldT u₀
    let newT := fun z=>fderiv ℝ back (f z) (oldT (f z))
    let newG := actualOriginalEndClockFreeWrittenAmbient (restMassActualNativeSpacetimeTensorPull (write ∘ f) H.g)
      newT (u₀ ∘ f)
    (∀z∈O,mfderiv NativeSpaceTimeModel STModel (write ∘ f) z (newT z)=D.a⁻¹ • H.T ((write ∘ f) z)) ∧
    EqOn newG (actualCoordinatePull f oldG) O ∧
    ((∀i j,ContDiffOn ℝ ∞ (fun z=>oldG z i j) V)→∀i j,ContDiffOn ℝ ∞ (fun z=>newG z i j) O) := by
  intro u₀ oldG newT newG
  have rt (z : X) (hz : z∈O) : fderiv ℝ f z (newT z)=oldT (f z) := by
    have zd : DifferentiableAt ℝ f z := (ff.contDiffAt (fo.mem_nhds hz)).differentiableAt (by simp)
    have bd : DifferentiableAt ℝ back (f z) := (bb.contDiffAt (Vo.mem_nhds (fV hz))).differentiableAt (by simp)
    have bg : back (f z)∈O := bO (fV hz)
    have fD : DifferentiableAt ℝ f (back (f z)) :=
      (ff.contDiffAt (fo.mem_nhds bg)).differentiableAt (by simp)
    have fr : (f ∘ back)=ᶠ[𝓝 (f z)](id:X→X) :=
      (Vo.eventually_mem (fV hz)).mono (fun y hy=>right hy)
    have K : (fderiv ℝ f (back (f z))).comp (fderiv ℝ back (f z))=ContinuousLinearMap.id ℝ X :=
      ((fD.hasFDerivAt.comp (f z) bd.hasFDerivAt).fderiv).symm.trans
        (fr.fderiv_eq.trans (hasFDerivAt_id (f z)).fderiv)
    have az : back (f z)=z := left hz
    rw [az] at K
    exact congrArg (fun L : X→L[ℝ]X=>L (oldT (f z))) K
  have Dchain (z : X) (hz : z∈O) : mfderiv NativeSpaceTimeModel STModel (write ∘ f) z=
      (mfderiv NativeSpaceTimeModel STModel write (f z)).comp (fderiv ℝ f z) := by
    have fd : DifferentiableAt ℝ f z := (ff.contDiffAt (fo.mem_nhds hz)).differentiableAt (by simp)
    have wd := (ws.contMDiffAt (Vo.mem_nhds (fV hz))).mdifferentiableAt (by simp)
    rw [mfderiv_comp z wd fd.mdifferentiableAt,mfderiv_eq_fderiv] <;> rfl
  have readT (z : X) (hz : z∈O) :
      mfderiv NativeSpaceTimeModel STModel (write ∘ f) z (newT z)=D.a⁻¹ • H.T ((write ∘ f) z) := by
    rw [Dchain z hz]
    change mfderiv NativeSpaceTimeModel STModel write (f z) (fderiv ℝ f z (newT z))=_
    rw [rt z hz]
    exact tv (f z) (fV hz)
  have cov : EqOn newG (actualCoordinatePull f oldG) O := by
    intro z hz
    have fd : DifferentiableAt ℝ f z := (ff.contDiffAt (fo.mem_nhds hz)).differentiableAt (by simp)
    let J := fderiv ℝ f z
    let β := chartB (restMassActualNativeSpacetimeTensorPull write H.g) (f z)
    let α := chartB (restMassActualNativeSpacetimeTensorPull (write ∘ f) H.g) z
    have old (u v : X) : α u v=β (J u) (J v) := by
      dsimp only [α,β]
      rw [the_native_spacetime_tensor_written_with_the_actual_event_differential_reads_every_pair_of_tangent_columns,
        the_native_spacetime_tensor_written_with_the_actual_event_differential_reads_every_pair_of_tangent_columns,
        Dchain z hz]
      rfl
    have evalβ (u v : X) : chartB oldG (f z) u v=
        nativeOriginalEndCylinderRankForm β (oldT (f z)) (Complex.normSq (u₀ (f z))) u v := by
      let R:=nativeOriginalEndCylinderRankForm β (oldT (f z)) (Complex.normSq (u₀ (f z)))
      change chartB oldG (f z) u v=R u v
      have axes (i j : Ix4) : oldG (f z) i j=R (eAxis i) (eAxis j) := rfl
      rw [chartB_eval]
      conv_rhs => rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
      simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,axes]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    ext i j
    rw [the_native_four_slot_coordinate_pull_is_evaluation_on_its_actual_jacobian_columns oldG f z fd,evalβ]
    change nativeOriginalEndCylinderRankForm α (newT z) (Complex.normSq (u₀ (f z))) (eAxis i) (eAxis j)=_
    rw [the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression,
      the_actual_end_cylinder_rank_form_uses_exactly_the_original_clock_free_metric_expression]
    simp only [old,show J (newT z)=oldT (f z) from rt z hz,J] <;> rfl
  refine ⟨readT,cov,?_⟩
  intro olds i j
  exact (actual_coordinatePull_smoothOn oldG f O V fo ff fV olds i j).congr (fun z hz=>congrFun (congrFun (cov hz) i) j)

#print axioms the_same_true_inverse_native_phase_change_transports_the_original_Killing_column_and_the_clock_free_rank_metric_on_its_own_room
end
end EMClassification.Tod3.C30RSeatFlux
