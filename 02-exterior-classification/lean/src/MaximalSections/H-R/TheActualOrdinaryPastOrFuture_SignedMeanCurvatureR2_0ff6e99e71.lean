import C30RTod5TheActualPowerGraphCurvatureAndPressureKeepTheirLiteralSignsInTheSameScaledPhysicalChartR2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-! The signed ordinary material time may be opposite the true exterior
clock. The physical spacelike pressure is preserved under either
orientation. The full mean curvature acquires exactly the same sign as
the true normalized conormal, with no identification of past normals
with future normals. -/
theorem c30rTod5_the_same_physical_graph_conormal_carries_the_true_pressure_and_the_exact_sign_of_either_original_material_time
    (G H:Cov2)(x y:SpaceTimeModel)(p q:GraphSlopeField)
    (J K:Matrix Ix4 Ix4 ℝ)(a c:ℝ)(ha:0<a)(hc:c≠0)(jk:J*K=1)
    (symG:((G x)⁻¹).transpose=(G x)⁻¹)
    (symH:((H y)⁻¹).transpose=(H y)⁻¹)
    (metric:(H y)⁻¹=a^2 • (K*((G x)⁻¹)*K.transpose))
    (differential:actualFillingTimeGraphConormal (q y)=
      c • (J.transpose.mulVec (actualFillingTimeGraphConormal (p x))))
    (ps:0<stationaryGraphPressure H q y):
    0<stationaryGraphPressure G p x ∧
    stationaryGraphPressure H q y=a^2*c^2*stationaryGraphPressure G p x ∧
    J.mulVec (fun i=>stationaryGraphNormalCoord H q y i)=
      (a*(c/|c|)) • (fun i=>stationaryGraphNormalCoord G p x i):=by
  let Q:=(G x)⁻¹
  let R:=(H y)⁻¹
  let u:=actualFillingTimeGraphConormal (p x)
  let v:=actualFillingTimeGraphConormal (q y)
  let P:=stationaryGraphPressure G p x
  let S:=stationaryGraphPressure H q y
  have rr:R=a^2 • (K*Q*K.transpose):=metric
  have vv:v=c • J.transpose.mulVec u:=differential
  obtain ⟨base,scalar⟩:=actualFilling_stationary_norm_pressure_transport J K Q u jk
  have raise:R.mulVec v=(a^2*c) • (K.mulVec (Q.mulVec u)):=by
    rw [rr,vv,Matrix.smul_mulVec,Matrix.mulVec_smul,base,smul_smul]
  have dot(s t:ℝ)(a b:Ix4→ℝ):(s • a) ⬝ᵥ (t • b)=(s*t)*(a ⬝ᵥ b):=by
    simp only [dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have px:P= -(u ⬝ᵥ Q.mulVec u):=actualFilling_true_pressure_same_full_conormal_quadratic G p x symG
  have py:S= -(v ⬝ᵥ R.mulVec v):=actualFilling_true_pressure_same_full_conormal_quadratic H q y symH
  have relation:S=a^2*c^2*P:=by
    rw [py,raise,vv,dot,actualFilling_dot_pair_transpose_vector,Matrix.mulVec_mulVec,jk,Matrix.one_mulVec,px]
    ring
  have pp:0<P:=(mul_pos_iff_of_pos_left (mul_pos (sq_pos_of_pos ha) (sq_pos_of_ne_zero hc))).mp (relation ▸ ps)
  have sqrtprice:Real.sqrt S=a * |c| * Real.sqrt P:=by
    have A:a^2*c^2=(a * |c|)^2:=by simp [mul_pow,sq_abs]
    rw [relation,A,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_nonneg ha.le (abs_nonneg c))]
  have left:(fun i=>stationaryGraphNormalCoord H q y i)=
      (-1/Real.sqrt S) • R.mulVec v:=by
    funext i
    rw [actualFilling_true_normal_same_full_conormal_raised]
    change -(R.mulVec v i)/Real.sqrt S=(-1/Real.sqrt S)*(R.mulVec v i)
    ring
  have right:(fun i=>stationaryGraphNormalCoord G p x i)=
      (-1/Real.sqrt P) • Q.mulVec u:=by
    funext i
    rw [actualFilling_true_normal_same_full_conormal_raised]
    change -(Q.mulVec u i)/Real.sqrt P=(-1/Real.sqrt P)*(Q.mulVec u i)
    ring
  refine ⟨pp,relation,?_⟩
  rw [left,right,Matrix.mulVec_smul,raise,Matrix.mulVec_smul,Matrix.mulVec_mulVec,jk,Matrix.one_mulVec,sqrtprice]
  simp only [smul_smul]
  congr 1
  field_simp [ha.ne',hc,(abs_pos.2 hc).ne',(Real.sqrt_pos.2 pp).ne']
  <;> ring

theorem c30rTod5_the_actual_power_curvature_detects_the_exact_clock_orientation_and_keeps_its_same_original_pressure
    (G H:Cov2)(F:SpaceTimeModel→SpaceTimeModel)(z:SpaceTimeModel)
    (p q:GraphSlopeField)(a c:ℝ)(ap:0<a)(cp:c≠0)
    (fF:ContDiffAt ℝ (1+1) F z)
    (J₀:SpaceTimeModel≃L[ℝ]SpaceTimeModel)(j₀:J₀.toContinuousLinearMap=fderiv ℝ F z)
    (conn:ConnectionMap (fun w=>a^2 • H w) G F z)
    (jh:MetricJetAt H z)(sh:(H z).transpose=H z)(dh:(H z).det<0)
    (vh:DifferentiableAt ℝ (stationaryGraphNormalCoord H q) z)
    (vg:DifferentiableAt ℝ (stationaryGraphNormalCoord G p) (F z))
    (read:∀ᶠ w in 𝓝 z,∃J K:Matrix Ix4 Ix4 ℝ,
      J*K=1 ∧ ((G (F w))⁻¹).transpose=(G (F w))⁻¹ ∧
      ((H w)⁻¹).transpose=(H w)⁻¹ ∧
      (H w)⁻¹=a^2 • (K*((G (F w))⁻¹)*K.transpose) ∧
      actualFillingTimeGraphConormal (q w)=
        c • J.transpose.mulVec (actualFillingTimeGraphConormal (p (F w))) ∧
      (∀(v:SpaceTimeModel)(i:Ix4),(fderiv ℝ F w v) i=J.mulVec (fun j=>v j) i) ∧
      0<stationaryGraphPressure H q w):
    0<stationaryGraphPressure G p (F z) ∧
    chartVectorDivergence H (stationaryGraphNormalCoord H q) z=
      (a*(c/|c|))*chartVectorDivergence G (stationaryGraphNormalCoord G p) (F z):=by
  have localRead:∀ᶠ w in 𝓝 z,0<stationaryGraphPressure G p (F w) ∧
      (a*(c/|c|)) • stationaryGraphNormalCoord G p (F w)=fderiv ℝ F w (stationaryGraphNormalCoord H q w):=by
    filter_upwards [read] with w hw
    obtain ⟨J,K,jk,sg,sh,M,C,R,pp⟩:=hw
    obtain ⟨P,_,v⟩:=
      c30rTod5_the_same_physical_graph_conormal_carries_the_true_pressure_and_the_exact_sign_of_either_original_material_time
        G H (F w) w p q J K a c ap cp jk sg sh M C pp
    refine ⟨P,?_⟩
    ext i
    rw [R]
    exact (congrFun v i).symm
  let V:=stationaryGraphNormalCoord H q
  let W:=stationaryGraphNormalCoord G p
  have gW:(fun w=>(a*(c/|c|)) • W w)∘F=ᶠ[𝓝 z] (fun w=>fderiv ℝ F w (V w)):=
    localRead.mono (fun _ h=>h.2)
  have hh:=c30rTod5_the_actual_written_divergence_cancels_one_positive_constant_metric_scale H V z a ap jh sh dh vh
  have eq:=chartVectorDivergence_rechart
    (V:=V) (V':=fun w=>(a*(c/|c|)) • W w) fF conn vh (vg.const_smul (a*(c/|c|))) gW J₀ j₀
  rw [nullArea_chartDivergence_const_smul G vg (a*(c/|c|)),hh] at eq
  exact ⟨(mem_of_mem_nhds localRead).1,eq.symm⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_physical_graph_conormal_carries_the_true_pressure_and_the_exact_sign_of_either_original_material_time
#print axioms EMClassification.Tod4.c30rTod5_the_actual_power_curvature_detects_the_exact_clock_orientation_and_keeps_its_same_original_pressure
