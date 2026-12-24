import TOD4_TOD5_GRAPH_ACTUAL_THE_TWO_SLOW_OFFSETS_AND_ONE_SMOOTH_MATCH_PRESERVE_THE_TRUE_TEMPORAL_CONE_IN_EACH_ORIGINAL_SCALED_END_ROOM_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod4
/-- Fix the model rebase once (for example from the round normal model to its
two normals and two screen variables). The event-dependent native coframe itself
absorbs the entire true dF, even if close to infinity it has a very large norm.
Only the constant frame rebase, not the event or stationary time, costs a factor. -/
theorem ClassificationInput.the_physical_balanced_end_frame_generates_its_own_scaled_native_chart_and_the_uniform_dual_clock_aperture_and_radial_ratio_used_in_the_actual_global_time_matching
    (H:ClassificationInput (M:=M) (S:=S)) {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (I:SpaceTimeModel≃L[ℝ]E)(F:E→M)(Fs:MDifferentiableAt 𝓘(ℝ,E) STModel F 0)
    (t rad:M→ℝ)(td:MDifferentiableAt STModel RModel t (F 0))
    (rd:MDifferentiableAt STModel RModel rad (F 0)) (c C:ℝ)(cp:0<c)(Cp:0<C):
    let p:=F 0
    let D:E→L[ℝ]TVec p:=mfderiv 𝓘(ℝ,E) STModel F 0
    let T:=fderiv ℝ (t∘F) 0
    let R:=fderiv ℝ (rad∘F) 0
    let U:=1+‖I.toContinuousLinearMap‖
    let V:=1+‖I.symm.toContinuousLinearMap‖
    Bijective D→Metric.ball T (c*‖T‖)⊆{b:E→L[ℝ]ℝ|∀v:E,FutureCausal H.g H.timeDirection p (D v)→0<b v}→
    ‖R‖≤C*‖T‖→∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      (∀z,L z=chartForward p p (D (I z))) ∧
      let T':=fderiv ℝ (actualGraphWriteOwnEndClock p L t) 0
      let R':=fderiv ℝ (actualGraphWriteOwnEndClock p L rad) 0
      T'=T.comp I.toContinuousLinearMap ∧ R'=R.comp I.toContinuousLinearMap ∧
      0<c/(U*V) ∧ 0<C*(U*V) ∧ Metric.ball T' ((c/(U*V))*‖T'‖)⊆H.actualGraphOwnScaledTemporalCone p L ∧
      ‖R'‖≤(C*(U*V))*‖T'‖:=by
  classical
  intro p D T R U V db aperture ratio
  let J:=I.toContinuousLinearMap
  let K:=I.symm.toContinuousLinearMap
  have ib:Bijective (chartForward p p):=by
    have src:p∈(extChartAt STModel p).source:=mem_extChartAt_source p
    have li:LeftInverse (chartBackward p p) (chartForward p p):=chartBackward_forward p p src
    have ri:RightInverse (chartBackward p p) (chartForward p p):=chartForward_backward p p src
    exact ⟨li.injective,ri.surjective⟩
  let G:SpaceTimeModel→L[ℝ]SpaceTimeModel:=(chartForward p p).comp (D.comp J)
  have gb:Bijective G:=ib.comp (db.comp I.bijective)
  let L:SpaceTimeModel≃L[ℝ]SpaceTimeModel:=(LinearEquiv.ofBijective G.toLinearMap gb).toContinuousLinearEquiv
  have fw(z:SpaceTimeModel):L z=chartForward p p (D (I z)):=rfl
  have back(z:E):L.symm (chartForward p p (D z))=I.symm z:=by
    apply L.injective
    rw [L.apply_symm_apply,fw,I.apply_symm_apply]
  have scalar(u:M→ℝ)(ud:MDifferentiableAt STModel RModel u p):
      fderiv ℝ (actualGraphWriteOwnEndClock p L u) 0=(fderiv ℝ (u∘F) 0).comp J:=by
    obtain ⟨_,_,read⟩:=actualGraph_original_end_clock_written_in_a_true_scaled_frame p L u ud
    apply ContinuousLinearMap.ext
    intro v
    have q:=read (D (I v))
    rw [back,I.symm_apply_apply] at q
    have chain:=congrArg (fun B:E→L[ℝ]TangentSpace RModel (u p)=>actualStationaryRealTangent (B (I v)))
      (mfderiv_comp 0 ud Fs)
    rw [mfderiv_eq_fderiv] at chain
    change fderiv ℝ (u∘F) 0 (I v)=actualStationaryRealTangent (mfderiv STModel RModel u p (D (I v))) at chain
    exact q.trans chain.symm
  refine ⟨L,fw,?_⟩
  intro T' R'
  have E₁:T'=T.comp J:=scalar t td
  have E₂:R'=R.comp J:=scalar rad rd
  have Jd:‖J‖≤U:=by dsimp [J,U];linarith
  have Kd:‖K‖≤V:=by dsimp [K,V];linarith
  have uP:0<U:=by dsimp [U];positivity
  have vP:0<V:=by dsimp [V];positivity
  have cc:0<c/(U*V):=div_pos cp (mul_pos uP vP)
  have tt:‖T'‖≤‖T‖*U:=by rw [E₁];exact (T.opNorm_comp_le J).trans (mul_le_mul_of_nonneg_left Jd (norm_nonneg _))
  have inv:T'.comp K=T:=by
    ext v
    rw [E₁]
    change T (I (I.symm v))=T v
    rw [I.apply_symm_apply]
  have ti:‖T‖≤‖T'‖*V:=(congrArg norm inv.symm).le.trans ((T'.opNorm_comp_le K).trans (mul_le_mul_of_nonneg_left Kd (norm_nonneg _)))
  refine ⟨E₁,E₂,cc,mul_pos Cp (mul_pos uP vP),?_,?_⟩
  · intro b near
    have near':‖b-T'‖<(c/(U*V))*‖T'‖:=by simpa only [Metric.mem_ball,dist_eq_norm] using near
    have gap:b.comp K-T=(b-T').comp K:=by
      ext v
      have h:=congrArg (fun B:E→L[ℝ]ℝ=>B v) inv
      change T' (K v)=T v at h
      change b (K v)-T v=b (K v)-T' (K v)
      rw [h]
    have inside:b.comp K∈Metric.ball T (c*‖T‖):=by
      rw [Metric.mem_ball,dist_eq_norm,gap]
      calc
        ‖(b-T').comp K‖≤‖b-T'‖*V:=((b-T').opNorm_comp_le K).trans (mul_le_mul_of_nonneg_left Kd (norm_nonneg _))
        _ < (c/(U*V)*‖T'‖)*V:=mul_lt_mul_of_pos_right near' vP
        _ ≤ (c/(U*V)*(‖T‖*U))*V:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tt cc.le) vP.le
        _ = c*‖T‖:=by field_simp [uP.ne',vP.ne']
    intro w wf
    obtain ⟨v,rfl⟩:=db.surjective w
    rw [back]
    exact aperture inside v wf
  · calc
      ‖R'‖≤‖R‖*U:=by rw [E₂];exact (R.opNorm_comp_le J).trans (mul_le_mul_of_nonneg_left Jd (norm_nonneg _))
      _≤(C*‖T‖)*U:=mul_le_mul_of_nonneg_right ratio uP.le
      _≤(C*(‖T'‖*V))*U:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ti Cp.le) uP.le
      _=(C*(U*V))*‖T'‖:=by ring
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_physical_balanced_end_frame_generates_its_own_scaled_native_chart_and_the_uniform_dual_clock_aperture_and_radial_ratio_used_in_the_actual_global_time_matching
