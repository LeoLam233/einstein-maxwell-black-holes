import integration_tod3.PairedFluxActualIntrinsicAtlas

/-! A crossing-room representative is registered by its inward germ
with the one genuine open original half. It then computes the exact
same switched divergence even if the centre of the room is on the
seam rather than inside that half. No Maxwell atlas on the outside
is required to compare the germs. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_two_true_original_switched_germs_pay_the_same_intrinsic_density_in_an_arbitrary_ambient_crossing_room
    (p q x : M) (hx : x∈(A.chart p).source∩(A.chart q).source)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (tr : ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (a b A₀ B₀ : SpaceModel→ℝ) (E J E₀ J₀ : SpaceModel→Tangent)
    (ad : DifferentiableAt ℝ A₀ (A.chart q x)) (bd : DifferentiableAt ℝ B₀ (A.chart q x))
    (ed : ∀ i,DifferentiableAt ℝ (fun y=>E₀ y i) (A.chart q x))
    (jd : ∀ i,DifferentiableAt ℝ (fun y=>J₀ y i) (A.chart q x))
    (de : ∀ i,DifferentiableAt ℝ (fun y=>E y i) (A.chart p x))
    (dj : ∀ i,DifferentiableAt ℝ (fun y=>J y i) (A.chart p x))
    (ra : A₀ ∘ A.transition p q=ᶠ[𝓝 (A.chart p x)]a)
    (rb : B₀ ∘ A.transition p q=ᶠ[𝓝 (A.chart p x)]b)
    (re : actualNativeSpatialVectorPull (A.transition p q) E₀=ᶠ[𝓝 (A.chart p x)]E)
    (rj : actualNativeSpatialVectorPull (A.transition p q) J₀=ᶠ[𝓝 (A.chart p x)]J) :
    actualNativeSwitchIntrinsicDensity (A.metric p) a b E J (A.chart p x)=
      actualNativeSwitchIntrinsicDensity (A.metric q) A₀ B₀ E₀ J₀ (A.chart q x) := by
  let y := A.chart p x
  let F := A.transition p q
  let z := F y
  let g := actualNativeSpatialMetricPull (A.metric q) F
  let Ep := actualNativeSpatialVectorPull F E₀
  let Jp := actualNativeSpatialVectorPull F J₀
  have r : F y=A.chart q x := A.transition_reads hx.1
  have yt : y∈(A.chart p).target := (A.chart p).map_source hx.1
  have zt : z∈(A.chart q).target := by
    change F y∈(A.chart q).target
    rw [r]
    exact (A.chart q).map_source hx.2
  have G := actual_spatialAtlas_local_written_overlap A p q x hx
  have Hg : g=ᶠ[𝓝 y]A.metric p := by
    filter_upwards [G] with v hv
    have eq := A.metricTransition p q ((A.chart p).symm v) hv.2
    rw [(A.chart p).right_inv hv.1] at eq
    exact eq.symm
  have gp : 0<(g y).det := by rw [Hg.self_of_nhds];exact A.metricPositive p y yt
  have hp := A.metricPositive q z zt
  have V := actual_native_spatial_same_volume_density (A.metric q) F y hp.le
  have nZ : 0<actualHorizontalChartDensity g y := Real.sqrt_pos_of_pos gp
  have inv : IsUnit (actualSpatialJacobian F y).det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have hz : (fderiv ℝ F y).det=0 := (actual_spatial_transfer_det (fderiv ℝ F y)).symm.trans h
    rw [hz,abs_zero,zero_mul] at V
    exact nZ.ne' V
  have hG : ∀ᶠ v in 𝓝 y,0≤(A.metric q (F v)).det := G.mono (fun v hv=>
    (A.metricPositive q _ ((A.chart q).map_source hv.2.2)).le)
  have hS : ∀ᶠ v in 𝓝 z,(A.metric q v).transpose=A.metric q v :=
    ((A.chart q).open_target.eventually_mem zt).mono (sym q)
  have gS : ∀ᶠ v in 𝓝 y,(g v).transpose=g v := (G.and Hg).mono (fun v hv=>by rw [hv.2];exact sym p v hv.1.1)
  have md (i j : Ix3) (p : M) (v : SpaceModel) (hv : v∈(A.chart p).target) :
      DifferentiableAt ℝ (fun t=>A.metric p t i j) v :=
    ((A.metricSmooth p i j v hv).contDiffAt ((A.chart p).open_target.mem_nhds hv)).differentiableAt (by simp)
  have gD (i j : Ix3) : DifferentiableAt ℝ (fun v=>g v i j) y :=
    (md i j p y yt).congr_of_eventuallyEq (Hg.mono (fun v h=>congrFun (congrFun h i) j))
  have EP (i : Ix3) : DifferentiableAt ℝ (fun v=>Ep v i) y :=
    (de i).congr_of_eventuallyEq (re.mono (fun v h=>congrFun h i))
  have JP (i : Ix3) : DifferentiableAt ℝ (fun v=>Jp v i) y :=
    (dj i).congr_of_eventuallyEq (rj.mono (fun v h=>congrFun h i))
  have cov := actual_native_switch_density_rechart (A.metric q) F y tr inv A₀ B₀ E₀ J₀
    (by rw [r];exact ad) (by rw [r];exact bd) hG hp (fun i j=>md i j q z zt) hS
    (fun i=>by rw [r];exact ed i) (fun i=>by rw [r];exact jd i) gp gD gS EP JP
  dsimp only at cov
  rw [←mul_assoc,←V] at cov
  have Q := mul_left_cancel₀ nZ.ne' cov
  rwa [actual_native_switched_same_chart_germ (A.metric p) g a b (A₀ ∘ F) (B₀ ∘ F) E J Ep Jp y Hg ra rb re rj,r] at Q

#print axioms actual_spin_two_true_original_switched_germs_pay_the_same_intrinsic_density_in_an_arbitrary_ambient_crossing_room
end
end EMClassification.Tod3.SwitchedFlux
