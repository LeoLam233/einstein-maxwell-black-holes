import C30RTod5TheTrueOpenGraphClockAndSameMetricPullbackPayTheirFullActualPressureAndCurvatureAfterOnePhysicalRechartR5
import TOD6_HORIZON_ACTUAL_AFFINE_METRIC_CONNECTION_SMOOTH_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped ContDiff Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

private theorem c30rTod5_old_regular_matrix_pair_has_trivial_radical
    (G:Cov2)(z v:SpaceTimeModel)(hd:IsUnit (G z).det)(hz:∀w,chartB G z w v=0):v=0:=by
  have r:(G z).mulVec (fun j=>v j)=0:=by
    funext i
    have hb:=hz (eAxis i)
    rw [chartB_eval] at hb
    have E(k:Ix4):eAxis i k=if k=i then (1:ℝ) else 0:=rfl
    simp only [E,ite_mul,one_mul,zero_mul,mul_ite] at hb
    rw [Finset.sum_eq_single i] at hb
    · change (∑ j:Ix4,G z i j*v j)=0
      simpa using hb
    · intro j _ ji
      simp [ji]
    · simp
  have s:((G z)⁻¹).mulVec ((G z).mulVec (fun j=>v j))=(fun j=>v j):=by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hd,Matrix.one_mulVec]
  rw [r,Matrix.mulVec_zero] at s
  ext j
  exact congrFun s.symm j

private theorem c30rTod5_old_regular_written_graph_normal_is_differentiable
    (G:Cov2)(p:GraphSlopeField)(x:SpaceTimeModel)
    (ginv:MetricJetAt (fun z=>(G z)⁻¹) x)(dp:∀i,DifferentiableAt ℝ (fun y=>p y i) x)
    (P:0<stationaryGraphPressure G p x):
    DifferentiableAt ℝ (stationaryGraphNormalCoord G p) x:=by
  let V:=stationaryGraphNormalCoord G p
  have each (i:Ix4):DifferentiableAt ℝ (fun z=>V z i) x:=
    stationaryGraphNormalCoord_differentiable G p x ginv dp P i
  have vread:V=fun z=>∑ i:Ix4,(V z i) • eAxis i:=by
    funext z
    exact (sum_smul_eAxis (V z)).symm
  change DifferentiableAt ℝ V x
  rw [vread]
  apply DifferentiableAt.fun_sum
  intro i _
  exact (each i).smul (differentiableAt_const _)

private theorem c30rTod5_old_constant_metric_scale_in_its_bilinear_slots
    (G:Cov2)(c:ℝ)(z u v:SpaceTimeModel):
    chartB (fun w=>c • G w) z u v=c*chartB G z u v:=by
  simp only [chartB_eval,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

set_option maxHeartbeats 0 in
/-- One may read the physical barrier in whichever of its genuine
regular rooms has the useful end model. Smoothness of the very
same metric and defining clock functions pays the curvature
transport without putting another connection or normal on that
piece of the original double. -/
theorem c30rTod5_the_same_smooth_metric_and_graph_clock_germs_transport_its_actual_barrier_pressure_and_all_four_curvature_terms
    (G H:Cov2)(F:SpaceTimeModel→SpaceTimeModel)(z:SpaceTimeModel)
    (p q:GraphSlopeField)(φ ψ:SpaceTimeModel→ℝ)(a c d:ℝ)(ap:0<a)(cp:0<c)
    (O P:Set SpaceTimeModel)(Oo:IsOpen O)(Po:IsOpen P)(zP:z∈P)(Fz:F z∈O)
    (gf:∀i j,ContDiffOn ℝ ∞ (fun x=>G x i j) O)(hf:∀i j,ContDiffOn ℝ ∞ (fun x=>H x i j) P)
    (sg:∀x i j,G x i j=G x j i)(sh:∀x i j,H x i j=H x j i)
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
  let R:Cov2:=fun w=>a^2 • H w
  have rn(w:SpaceTimeModel)(W:w∈P):(R w).det≠0:=by
    have f:Fintype.card Ix4=4:=rfl
    change ((a^2) • H w).det≠0
    rw [Matrix.det_smul,f]
    exact mul_ne_zero (pow_ne_zero _ (sq_pos_of_pos ap).ne') (dh w W).ne
  obtain ⟨CG,gJ⟩:=horizon_written_metricConnectionAt_of_smooth_coefficients G Oo gf (fun w W=>(dg w W).ne) sg Fz
  obtain ⟨CR,_⟩:=horizon_written_metricConnectionAt_of_smooth_coefficients R Po
    (fun i j=>(contDiffOn_const (c:=a^2)).mul (hf i j)) rn
    (by intro w i j;change a^2*H w i j=a^2*H w j i;rw [sh w i j]) zP
  have hJ:MetricJetAt H z:=fun i j=>((hf i j z zP).contDiffAt (Po.mem_nhds zP)).differentiableAt (by norm_num)
  have rJ:MetricJetAt R z:=fun i j=>(hJ i j).const_mul (a^2)
  have SG(w:SpaceTimeModel):(G w).transpose=G w:=by
    ext i j
    exact sg w j i
  have SH(w:SpaceTimeModel):(H w).transpose=H w:=by
    ext i j
    exact sh w j i
  obtain ⟨L₀,J₀⟩:=(mem_of_mem_nhds same).2.2.1
  have gunit:IsUnit (G (F z)).det:=isUnit_iff_ne_zero.2 (dg (F z) Fz).ne
  have hi:WrittenIsometryAt R G F z:=by
    refine ⟨F₂,?_⟩
    filter_upwards [same] with w hw
    intro u v
    change chartB G (F w) (fderiv ℝ F w u) (fderiv ℝ F w v)=chartB R w u v
    rw [c30rTod5_old_constant_metric_scale_in_its_bilinear_slots H (a^2)]
    exact hw.2.2.2.2.2.2.1 u v
  have sur:Surjective (fderiv ℝ F z):=by rw [←J₀];exact L₀.surjective
  have gSym(u v:SpaceTimeModel):chartB G (F z) u v=chartB G (F z) v u:=by
    rw [chartB_eval,chartB_eval,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [sg (F z) j i]
    ring
  have conn:=writtenIsometry_connection_map hi CR CG rJ (rn z zP) gJ (dg (F z) Fz).ne gSym sur
    (fun u v h=>by
      apply sub_eq_zero.mp
      apply c30rTod5_old_regular_matrix_pair_has_trivial_radical G (F z) (u-v) gunit
      intro w
      rw [map_sub,h w,sub_self])
  have reads:∀ᶠ w in 𝓝 z,∃J K:Matrix Ix4 Ix4 ℝ,
      J*K=1 ∧ ((G (F w))⁻¹).transpose=(G (F w))⁻¹ ∧
      ((H w)⁻¹).transpose=(H w)⁻¹ ∧
      (H w)⁻¹=a^2 • (K*((G (F w))⁻¹)*K.transpose) ∧
      actualFillingTimeGraphConormal (q w)=
        c • J.transpose.mulVec (actualFillingTimeGraphConormal (p (F w))) ∧
      (∀(v:SpaceTimeModel)(i:Ix4),(fderiv ℝ F w v) i=J.mulVec (fun j=>v j) i) ∧
      0<stationaryGraphPressure H q w:=by
    filter_upwards [same,eventually_eventually_nhds.mpr clock] with w hw cw
    obtain ⟨hp,ho,⟨L,l⟩,dF,dφ,dψ,met,pr,qr,pres⟩:=hw
    let J:=fluxTransferMatrix L.toContinuousLinearMap
    let K:=fluxTransferMatrix L.symm.toContinuousLinearMap
    have kug:IsUnit (G (F w)).det:=isUnit_iff_ne_zero.2 (dg (F w) ho).ne
    have KJ: J*K=1:=by
      have eq:L.toContinuousLinearMap.comp L.symm.toContinuousLinearMap=ContinuousLinearMap.id ℝ SpaceTimeModel:=by
        apply ContinuousLinearMap.ext
        intro v
        exact L.apply_symm_apply v
      change fluxTransferMatrix L.toContinuousLinearMap*fluxTransferMatrix L.symm.toContinuousLinearMap=1
      rw [←fluxTransferMatrix_comp,eq]
      ext i j
      rw [fluxTransferMatrix_apply]
      change (if i=j then (1:ℝ) else 0)=(1:Matrix Ix4 Ix4 ℝ) i j
      rw [Matrix.one_apply]
    have IK:=c30rTod5_the_same_rescaled_metric_pullback_pays_its_own_written_inverse_in_the_true_chart_transition G H F w a ap kug L l met
    have qc:=c30rTod5_the_original_defining_function_germ_gives_the_full_four_coordinate_conormal_transport F w φ ψ c d dφ dψ dF cw
    rw [pr,qr,←l] at qc
    refine ⟨J,K,KJ,by rw [Matrix.transpose_nonsing_inv,SG],by rw [Matrix.transpose_nonsing_inv,SH],IK,qc,?_,pres⟩
    intro v i
    rw [←l]
    change (axisRead i) (L v)=_
    conv_lhs => rw [←sum_smul_eAxis v,map_sum,map_sum]
    simp only [J,Matrix.mulVec,dotProduct,fluxTransferMatrix_apply,map_smul,smul_eq_mul,mul_comm]
    rfl
  obtain ⟨J,K,jk,gs,hs,m,con,_,pr⟩:=mem_of_mem_nhds reads
  have vp:0<stationaryGraphPressure G p (F z):=
    (c30rTod5_the_actual_scaled_graph_pressure_and_normal_transport_with_only_the_literal_conormal_and_the_same_metric_scale
      G H (F z) z p q J K a c ap cp jk gs hs m con pr).1
  have Gh:=actualMatrix_inverse_coefficient_contDiffOn O G gf (fun w W=>(dg w W).ne)
  have Hh:=actualMatrix_inverse_coefficient_contDiffOn P H hf (fun w W=>(dh w W).ne)
  exact c30rTod5_the_actual_scaled_power_graph_keeps_pressure_and_four_dimensional_curvature_under_the_same_physical_rechart
    G H F z p q a c ap cp F₂ L₀ J₀ conn hJ (SH z) (dh z zP)
    (c30rTod5_old_regular_written_graph_normal_is_differentiable H q z (fun i j=>((Hh i j z zP).contDiffAt (Po.mem_nhds zP)).differentiableAt (by norm_num)) dq pr)
    (c30rTod5_old_regular_written_graph_normal_is_differentiable G p (F z) (fun i j=>((Gh i j (F z) Fz).contDiffAt (Oo.mem_nhds Fz)).differentiableAt (by norm_num)) dp vp)
    reads

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_smooth_metric_and_graph_clock_germs_transport_its_actual_barrier_pressure_and_all_four_curvature_terms
