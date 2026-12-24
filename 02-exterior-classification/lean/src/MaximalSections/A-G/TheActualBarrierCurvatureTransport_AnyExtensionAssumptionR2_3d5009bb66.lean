import C30RTod5TheSameSmoothPhysicalRechartPaysTheCompleteBarrierPressureAndCurvatureWithoutAnySeparateConnectionInputR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped ContDiff Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-- A measured graph pressure and mean curvature are open-germ
quantities of their very same original written graph. -/
theorem c30rTod5_the_actual_stationary_pressure_and_full_curvature_only_read_the_same_true_metric_germ
    (G H:Cov2)(p:GraphSlopeField)(z:SpaceTimeModel)(h:G=ᶠ[𝓝 z]H):
    stationaryGraphPressure G p z=stationaryGraphPressure H p z ∧
    chartVectorDivergence G (stationaryGraphNormalCoord G p) z=
      chartVectorDivergence H (stationaryGraphNormalCoord H p) z:=by
  have E:=h.eq_of_nhds
  have hp:stationaryGraphPressure G p z=stationaryGraphPressure H p z:=by
    simp [stationaryGraphPressure,E]
  have normal:stationaryGraphNormalCoord G p=ᶠ[𝓝 z]stationaryGraphNormalCoord H p:=
    h.mono (fun w e=>by simp [stationaryGraphNormalCoord,stationaryGraphPressure,e])
  have derSlot (i j k:Ix4):chartPartial (fun w=>G w i j) z k=chartPartial (fun w=>H w i j) z k:=by
    have A:(fun w=>G w i j)=ᶠ[𝓝 z](fun w=>H w i j):=h.mono (fun w e=>congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M i j) e)
    rw [chartPartial,chartPartial,A.fderiv_eq]
  have ch(i j k:Ix4):christoffel G z i j k=christoffel H z i j k:=by
    simp [christoffel,E,derSlot]
  refine ⟨hp,?_⟩
  rw [nullArea_chartDivergence_congr_germ G normal]
  simp only [chartVectorDivergence,ch]

private def c30rTod5OpenRoomWrittenSymmetrization (G:Cov2):Cov2:=
  fun w=>(1/2:ℝ) • (G w+(G w).transpose)

private theorem c30rTod5_true_open_room_written_symmetrization_entry
    (G:Cov2)(x:SpaceTimeModel)(i j:Ix4):
    c30rTod5OpenRoomWrittenSymmetrization G x i j=(G x i j+G x j i)/2:=by
  unfold c30rTod5OpenRoomWrittenSymmetrization
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.transpose_apply,smul_eq_mul]
  ring

private theorem c30rTod5_true_open_room_written_symmetrization_preserves_the_actual_symmetric_matrix
    (G:Cov2)(x:SpaceTimeModel)(S:(G x).transpose=G x):
    c30rTod5OpenRoomWrittenSymmetrization G x=G x:=by
  unfold c30rTod5OpenRoomWrittenSymmetrization
  rw [S]
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  ring

set_option maxHeartbeats 0 in
/-- Each symmetric representative agrees exactly on the original
open physical room. Neither the ambient metric nor its regularity
is required on unphysical sides of a chart. -/
theorem c30rTod5_the_actual_barrier_pressure_and_curvature_transport_need_only_the_two_open_physical_metric_rooms
    (G H:Cov2)(F:SpaceTimeModel→SpaceTimeModel)(z:SpaceTimeModel)
    (p q:GraphSlopeField)(φ ψ:SpaceTimeModel→ℝ)(a c d:ℝ)(ap:0<a)(cp:0<c)
    (O P:Set SpaceTimeModel)(Oo:IsOpen O)(Po:IsOpen P)(zP:z∈P)(Fz:F z∈O)
    (gf:∀i j,ContDiffOn ℝ ∞ (fun x=>G x i j) O)(hf:∀i j,ContDiffOn ℝ ∞ (fun x=>H x i j) P)
    (sg:∀x∈O,(G x).transpose=G x)(sh:∀x∈P,(H x).transpose=H x)
    (dg:∀x∈O,(G x).det<0)(dh:∀x∈P,(H x).det<0)
    (dp:∀ i,DifferentiableAt ℝ (fun x=>p x i) (F z))
    (dq:∀ i,DifferentiableAt ℝ (fun x=>q x i) z)
    (F₂:ContDiffAt ℝ (1+1) F z)
    (clock:ψ=ᶠ[𝓝 z]fun w=>c*φ (F w)+d)
    (same:∀ᶠ w in 𝓝 z,
      w∈P ∧ F w∈O ∧
      (∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,L.toContinuousLinearMap=fderiv ℝ F w) ∧
      DifferentiableAt ℝ F w ∧ DifferentiableAt ℝ φ (F w) ∧ DifferentiableAt ℝ ψ w ∧
      (∀u v,chartB G (F w) (fderiv ℝ F w u) (fderiv ℝ F w v)=a^2*chartB H w u v) ∧
      graphActualClockCovector φ (F w)=actualFillingTimeGraphConormal (p (F w)) ∧
      graphActualClockCovector ψ w=actualFillingTimeGraphConormal (q w) ∧
      0<stationaryGraphPressure H q w):
    0<stationaryGraphPressure G p (F z) ∧
    chartVectorDivergence H (stationaryGraphNormalCoord H q) z=
      a*chartVectorDivergence G (stationaryGraphNormalCoord G p) (F z):=by
  let G':Cov2:=c30rTod5OpenRoomWrittenSymmetrization G
  let H':Cov2:=c30rTod5OpenRoomWrittenSymmetrization H
  have eg(w:SpaceTimeModel)(W:w∈O):G' w=G w:=
    c30rTod5_true_open_room_written_symmetrization_preserves_the_actual_symmetric_matrix G w (sg w W)
  have eh(w:SpaceTimeModel)(W:w∈P):H' w=H w:=
    c30rTod5_true_open_room_written_symmetrization_preserves_the_actual_symmetric_matrix H w (sh w W)
  have gf':∀i j,ContDiffOn ℝ ∞ (fun x=>G' x i j) O:=fun i j=>(gf i j).congr (fun x X=>by rw [eg x X])
  have hf':∀i j,ContDiffOn ℝ ∞ (fun x=>H' x i j) P:=fun i j=>(hf i j).congr (fun x X=>by rw [eh x X])
  have sg':∀w i j,G' w i j=G' w j i:=by
    intro w i j
    dsimp only [G']
    rw [c30rTod5_true_open_room_written_symmetrization_entry,c30rTod5_true_open_room_written_symmetrization_entry,add_comm]
  have sh':∀w i j,H' w i j=H' w j i:=by
    intro w i j
    dsimp only [H']
    rw [c30rTod5_true_open_room_written_symmetrization_entry,c30rTod5_true_open_room_written_symmetrization_entry,add_comm]
  have dg':∀w∈O,(G' w).det<0:=fun w W=>by rw [eg w W];exact dg w W
  have dh':∀w∈P,(H' w).det<0:=fun w W=>by rw [eh w W];exact dh w W
  have final:=c30rTod5_the_same_smooth_metric_and_graph_clock_germs_transport_its_actual_barrier_pressure_and_all_four_curvature_terms
    G' H' F z p q φ ψ a c d ap cp O P Oo Po zP Fz gf' hf' sg' sh' dg' dh' dp dq F₂ clock
    (by
      filter_upwards [same] with w hw
      obtain ⟨wp,fo,R,fD,pD,sD,shape,pe,qe,pos⟩:=hw
      refine ⟨wp,fo,R,fD,pD,sD,?_,pe,qe,?_⟩
      · intro u v
        simp only [chartB_eval,eg (F w) fo,eh w wp] at shape ⊢
        exact shape u v
      · simpa only [stationaryGraphPressure,eh w wp] using pos)
  obtain ⟨gp,gK⟩:=
    c30rTod5_the_actual_stationary_pressure_and_full_curvature_only_read_the_same_true_metric_germ
      G' G p (F z) ((Oo.eventually_mem Fz).mono eg)
  obtain ⟨_,hK⟩:=
    c30rTod5_the_actual_stationary_pressure_and_full_curvature_only_read_the_same_true_metric_germ
      H' H q z ((Po.eventually_mem zP).mono eh)
  rwa [gp,gK,hK] at final

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_barrier_pressure_and_curvature_transport_need_only_the_two_open_physical_metric_rooms
