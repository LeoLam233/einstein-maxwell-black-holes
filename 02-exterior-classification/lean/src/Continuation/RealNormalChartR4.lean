import C30RLead14NativeShapeR4
import TOD4_GRAPH_ACTUAL_TILTED_TRUE_NATIVE_NORMAL_CHART_R7
import TOD4_GRAPH_ACTUAL_NATIVE_MAXIMAL_TRACE_RECHART

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap TopologicalSpace
open Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 0 in
set_option maxRecDepth 3200 in
/-- Starting at the original maximal graph event, construct one true
smooth centered normal reparametrization. Its neighborhood carries the
same induced form, shape, normal, ambient point, and maximal equation. -/
theorem c30rLead14_same_actual_maximal_immersion_admits_a_real_normal_chart
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel)
    (x : SpaceModel) (U : Set SpaceModel) (Uo : IsOpen U) (X : x∈U)
    (W : Set SpaceTimeModel) (jW : MapsTo j U W)
    (B : ContDiffOn ℝ ∞ (chartB G) W)
    (J : ContDiffOn ℝ ∞ j U) (N : ContDiffOn ℝ ∞ n U)
    (Hdet : ∀ y∈U,IsUnit (actualGraphImmersionNativeH G j y).det)
    (MN : ∀ y∈U,MetricJetAt G (j y) ∧ MetricConnectionAt G (j y) ∧
      (∀ v,(∀ w,chartB G (j y) w v=0)→v=0) ∧
      (∀ a,chartB G (j y) (n y) (fderiv ℝ j y a)=0)∧
      chartB G (j y) (n y) (n y)= -1 ∧ actualGraphImmersionMaximalGauge G j n y=0)
    (P : ∀ a : Tangent,a≠0→0<spinPhysicalQuadratic (actualGraphImmersionNativeH G j x) a) :
    ∃ (F : SpaceModel→SpaceModel) (V : Set SpaceModel),
      IsOpen V ∧ (0:SpaceModel)∈V ∧ F 0=x ∧ MapsTo F V U ∧ ContDiff ℝ ∞ F ∧
      let j' := j∘F
      let n' := n∘F
      let H := actualGraphImmersionNativeH G j'
      H 0=1 ∧ (∀ a,graphMetricD H 0 a=0) ∧
      (∀ i l,ContDiffOn ℝ ∞ (fun y=>H y i l) V) ∧
      (∀ y∈V,IsUnit (H y).det) ∧ ContDiffOn ℝ ∞ j' V ∧ ContDiffOn ℝ ∞ n' V ∧
      ∀ y∈V,MetricJetAt G (j' y) ∧ MetricConnectionAt G (j' y) ∧
        (∀ v,(∀ w,chartB G (j' y) w v=0)→v=0) ∧
        (∀ a,chartB G (j' y) (n' y) (fderiv ℝ j' y a)=0)∧
        chartB G (j' y) (n' y) (n' y)= -1 ∧ actualGraphImmersionMaximalGauge G j' n' y=0 := by
  have Jd (y : SpaceModel) (Y : y∈U) : ContDiffAt ℝ 2 j y :=
    ((J.contDiffAt (Uo.mem_nhds Y)).of_le (by simp))
  obtain ⟨I,F₀,F₁,metric₀,metric₁⟩ :=
    actualGraph_true_normal_rechart_has_actual_induced_metric_zero_jet G j n x
      (MN x X).1 (MN x X).2.1 (Jd x X) (MN x X).2.2.2.2.1
      (MN x X).2.2.2.1 (MN x X).2.2.1 P
  let Γ := actualGraphNativeBundledGamma G j x
  let F := actualHorizontalNormalCoordinate x I Γ
  let C := F ⁻¹' U
  let j' := j∘F
  let n' := n∘F
  let H := actualGraphImmersionNativeH G j'
  have FS : ContDiff ℝ ∞ F := by
    change ContDiff ℝ ∞ (fun y=>x+I y-(1/2:ℝ) • Γ (I y) (I y))
    have cs : ContDiff ℝ ∞ (fun y=>Γ (I y)) := Γ.contDiff.comp I.contDiff
    exact (contDiff_const.add I.contDiff).sub ((cs.clm_apply I.contDiff).const_smul _)
  have fC : Continuous F := FS.continuous
  have Copen : IsOpen C := IsOpen.preimage (f:=F) fC Uo
  have Fzero : F 0=x := F₀
  have C₀ : (0:SpaceModel)∈C := by change F 0∈U; rwa [Fzero]
  have dm (y : SpaceModel) (Y : y∈C) : DifferentiableAt ℝ j (F y) :=
    (Jd (F y) Y).differentiableAt (by decide)
  have fnear (y : SpaceModel) (Y : y∈C) : ∀ᶠ t in 𝓝 y,DifferentiableAt ℝ F t ∧ DifferentiableAt ℝ j (F t) :=
    (show ∀ᶠ t in 𝓝 y,t∈C from Copen.mem_nhds Y).mono
      (fun t T=>⟨FS.differentiable (by simp) t,dm t T⟩)
  have FJ (y : SpaceModel) (Y : y∈C) : fderiv ℝ j' y=(fderiv ℝ j (F y)).comp (fderiv ℝ F y) :=
    ((dm y Y).hasFDerivAt.comp y ((FS.differentiable (by simp)) y).hasFDerivAt).fderiv
  let h : SpatialCov2 := fun y i l=>actualGraphNativeInducedMetricCLM G j (F y)
    (fderiv ℝ F y (endUnitAxis i)) (fderiv ℝ F y (endUnitAxis l))
  have eq (y : SpaceModel) (Y : y∈C) (i l : Ix3) : H y i l=h y i l := by
    change chartB G (j (F y)) ((fderiv ℝ j' y) (endUnitAxis i)) ((fderiv ℝ j' y) (endUnitAxis l))=h y i l
    rw [FJ y Y]
    change _ = actualGraphNativeInducedMetricCLM G j (F y)
      (fderiv ℝ F y (endUnitAxis i)) (fderiv ℝ F y (endUnitAxis l))
    rw [actualGraph_native_induced_metricCLM_reads_true_immersion]; rfl
  have H₀ : H 0=1 := by
    have e : H 0=h 0 := Matrix.ext (eq 0 C₀)
    exact e.trans metric₀
  have dh (a : SpaceModel) : graphMetricD H 0 a=0 := by
    ext i l
    change fderiv ℝ (fun y=>H y i l) 0 a=0
    have E : (fun y=>H y i l)=ᶠ[𝓝 (0:SpaceModel)] (fun y=>h y i l) :=
      (show ∀ᶠ y in 𝓝 (0:SpaceModel),y∈C from Copen.mem_nhds C₀).mono (fun y Y=>eq y Y i l)
    rw [E.fderiv_eq]; exact metric₁ i l a
  have PULL (y : SpaceModel) (Y : y∈C) :
      H y=actualNativeSpatialMetricPull (actualGraphImmersionNativeH G j) F y :=
    (actualGraph_true_induced_h_K_read_same_spatial_rechart G j n F y
      (Jd (F y) Y) (FS.contDiffAt.of_le (by simp)) (fnear y Y) (MN (F y) Y).2.2.2.1).1
  have d0 : (actualSpatialJacobian F 0).det≠0 := by
    intro bad
    have d := congrArg Matrix.det (PULL 0 C₀)
    rw [H₀,Matrix.det_one] at d
    change 1=(((actualSpatialJacobian F 0).transpose*actualGraphImmersionNativeH G j (F 0))*
      actualSpatialJacobian F 0).det at d
    rw [Matrix.det_mul,bad,mul_zero] at d
    exact one_ne_zero d
  let V := C ∩ {y | (actualSpatialJacobian F y).det≠0}
  have jacCont : Continuous (fun y=>(actualSpatialJacobian F y).det) := by
    let P := actualSpatialJacobian F
    have C (i l : Ix3) : Continuous (fun y=>P y i l) :=
      continuous_iff_continuousAt.mpr (fun y=>
        (actual_spatial_jacobian_slot_jet F y (FS.contDiffAt.of_le (by simp)) i l).continuousAt)
    have formula : (fun y=>(P y).det)=(fun y=>
      P y 0 0*P y 1 1*P y 2 2-P y 0 0*P y 1 2*P y 2 1
      -P y 0 1*P y 1 0*P y 2 2+P y 0 1*P y 1 2*P y 2 0
      +P y 0 2*P y 1 0*P y 2 1-P y 0 2*P y 1 1*P y 2 0) :=
      funext (fun y=>Matrix.det_fin_three (P y))
    change Continuous (fun y=>(P y).det)
    rw [formula]
    exact (((((((C 0 0).mul (C 1 1)).mul (C 2 2)).sub (((C 0 0).mul (C 1 2)).mul (C 2 1))).sub
      (((C 0 1).mul (C 1 0)).mul (C 2 2))).add (((C 0 1).mul (C 1 2)).mul (C 2 0))).add
      (((C 0 2).mul (C 1 0)).mul (C 2 1))).sub (((C 0 2).mul (C 1 1)).mul (C 2 0))
  have Qo : IsOpen ({z : ℝ|z≠0}) := isOpen_ne
  have Vo : IsOpen ({y : SpaceModel|(actualSpatialJacobian F y).det≠0}) := Qo.preimage jacCont
  have Vopen : IsOpen V := Copen.inter Vo
  have V₀ : (0:SpaceModel)∈V := ⟨C₀,d0⟩
  have Vmap : MapsTo F V U := fun _ Y=>Y.1
  have jS : ContDiffOn ℝ ∞ j' V := J.comp FS.contDiffOn Vmap
  have nS : ContDiffOn ℝ ∞ n' V := N.comp FS.contDiffOn Vmap
  have maps : MapsTo j' V W := fun _ Y=>jW (Vmap Y)
  have BS : ContDiffOn ℝ ∞ (chartB G∘j') V := B.comp jS maps
  have jp (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>fderiv ℝ j' y (endUnitAxis i)) V :=
    (jS.fderiv_of_isOpen Vopen (m:=∞) (by simp)).clm_apply (contDiffOn_const (c:=endUnitAxis i))
  have hs (i l : Ix3) : ContDiffOn ℝ ∞ (fun y=>H y i l) V :=
    (BS.clm_apply (jp i)).clm_apply (jp l)
  have hI (y : SpaceModel) (Y : y∈V) : IsUnit (H y).det := by
    rw [PULL y Y.1]
    change IsUnit (((actualSpatialJacobian F y).transpose*actualGraphImmersionNativeH G j (F y))*
      actualSpatialJacobian F y).det
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    have a : IsUnit (actualSpatialJacobian F y).det := isUnit_iff_ne_zero.mpr Y.2
    exact (a.mul (Hdet (F y) Y.1)).mul a
  refine ⟨F,V,Vopen,V₀,F₀,Vmap,FS,H₀,dh,hs,hI,jS,nS,?_⟩
  intro y Y
  have md := MN (F y) Y.1
  refine ⟨md.1,md.2.1,md.2.2.1,?_,md.2.2.2.2.1,?_⟩
  · intro a
    change chartB G (j (F y)) (n (F y)) (fderiv ℝ j' y a)=0
    rw [FJ y Y.1,ContinuousLinearMap.comp_apply]
    exact md.2.2.2.1 _
  · rw [actualGraph_same_true_maximal_condition_under_spatial_rechart G j n F y md.2.1
      (Jd (F y) Y.1) (FS.contDiffAt.of_le (by simp)) (fnear y Y.1) md.2.2.2.1
      (Hdet (F y) Y.1).ne_zero Y.2]
    exact md.2.2.2.2.2

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_same_actual_maximal_immersion_admits_a_real_normal_chart
