import integration_tod3.SpinActualMarkedGlobalDirac

/-! The actual global Dirac maps genuine smooth compact spinors
to genuine smooth compact spinors. All coefficients are computed
in the same physical atlas with the same orientation markings. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9500000

theorem actual_native_spin_matrix_product_smooth_on
    (U : Set SpaceModel) (P Q : SpaceModel→SpinRealMatrix)
    (Pdiff : ∀ a b,ContDiffOn ℝ ∞ (fun x=>P x a b) U)
    (Qdiff : ∀ a b,ContDiffOn ℝ ∞ (fun x=>Q x a b) U) (a b : Ix3) :
    ContDiffOn ℝ ∞ (fun y=>(P y*Q y) a b) U := by
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum (fun k _=>(Pdiff a k).mul (Qdiff k b))

theorem actual_native_spin_christoffel_smooth_on_det
    (U : Set SpaceModel) (hU : IsOpen U) (h : SpatialCov2)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun x=>h x a b) U)
    (D : ∀ x∈U,(h x).det≠0) (i a b : Ix3) :
    ContDiffOn ℝ ∞ (fun y=>actualNativeSpinGamma h i y a b) U := by
  have P (c d k : Ix3) : ContDiffOn ℝ ∞ (fun y=>normCutSpatialPartial (fun x=>h x c d) y k) U :=
    actual_native_spin_PartialMatrix_smooth U hU h H k c d
  have V (k : Ix3) : ContDiffOn ℝ ∞ (fun y=>(h y)⁻¹ a k*
      (normCutSpatialPartial (fun x=>h x b k) y i+normCutSpatialPartial (fun x=>h x i k) y b-
        normCutSpatialPartial (fun x=>h x i b) y k)/2) U :=
    ((actualMatrix_inverse_coefficient_contDiffOn U h H D a k).mul (((P b k i).add (P i k b)).sub (P i b k))).div_const 2
  exact (ContDiffOn.sum (fun k _=>V k)).congr (fun y _=>norm_original_true_spatial_Christoffel_axes h y a i b)

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def SmoothSection (F : ActualC30RMarkedSpinLift A) (s : ∀ x,F.PhysicalFiber x) : Prop :=
  ∀ p a,ContDiffOn ℝ ∞ (fun y=>F.writtenSection s p y a) (A.chart p).target

def sectionSupport (F : ActualC30RMarkedSpinLift A) (s : ∀ x,F.PhysicalFiber x) : Set M :=
  closure {x | s x≠F.realZero x}

theorem smooth_is_C1 (F : ActualC30RMarkedSpinLift A) {s : ∀ x,F.PhysicalFiber x}
    (h : F.SmoothSection s) : F.C1Section s := by
  intro p y hy a
  exact ((h p a y hy).contDiffAt ((A.chart p).open_target.mem_nhds hy)).differentiableAt (by simp)

theorem markedInverseFrame_smooth (F : ActualC30RMarkedSpinLift A) (p : M) (a b : Ix3) :
    ContDiffOn ℝ ∞ (fun y=>(F.coframe p y)⁻¹ a b) (A.chart p).target :=
  actualMatrix_inverse_coefficient_contDiffOn (A.chart p).target (F.coframe p)
    (F.coframeSmooth p) (fun _ hy=>(F.coframe_rank_in_own_target p hy).ne_zero) a b

theorem actual_marked_frameGamma_smooth (F : ActualC30RMarkedSpinLift A) (p : M) (i a b : Ix3) :
    ContDiffOn ℝ ∞ (fun y=>F.frameGamma p i y a b) (A.chart p).target := by
  let U := (A.chart p).target
  let G := fun y=>actualNativeSpinGamma (A.metric p) i y
  let P := F.coframe p
  let Q := fun y=>(P y)⁻¹
  let dP := fun y=>actualNativeSpinPartialMatrix P i y
  have H (c d : Ix3) : ContDiffOn ℝ ∞ (fun y=>G y c d) U :=
    actual_native_spin_christoffel_smooth_on_det U (A.chart p).open_target (A.metric p)
      (A.metricSmooth p) (fun y hy=>(A.metricPositive p y hy).ne') i c d
  have V (c d : Ix3) : ContDiffOn ℝ ∞ (fun y=>dP y c d) U :=
    actual_native_spin_PartialMatrix_smooth U (A.chart p).open_target P (F.coframeSmooth p) i c d
  change ContDiffOn ℝ ∞ (fun y=>((P y*G y-dP y)*Q y) a b) U
  exact actual_native_spin_matrix_product_smooth_on U (fun y=>P y*G y-dP y) Q
    (fun c d=>(actual_native_spin_matrix_product_smooth_on U P G (F.coframeSmooth p) H c d).sub (V c d))
    (F.markedInverseFrame_smooth p) a b

theorem actual_marked_frameSpinCov_smooth
    (F : ActualC30RMarkedSpinLift A) (p : M) (u : SpaceModel→Spin)
    (H : ∀ a,ContDiffOn ℝ ∞ (fun y=>u y a) (A.chart p).target) (i : Ix3) (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun y=>F.frameSpinCov p i u y j) (A.chart p).target := by
  let U := (A.chart p).target
  let L := fun y=>actualSpinSkewCoefficients (F.frameGamma p i y)
  let Aₛ := fun y=>actualNativeSpinConnectionQuaternion (L y)
  have AP : ContDiffOn ℝ ∞ (fun y=>(Aₛ y).1) U := contDiffOn_const
  have AV (a : Ix3) : ContDiffOn ℝ ∞ (fun y=>(Aₛ y).2 a) U := by
    fin_cases a
    · exact ((F.actual_marked_frameGamma_smooth p i 2 1).neg).div_const 2
    · exact (F.actual_marked_frameGamma_smooth p i 2 0).div_const 2
    · exact ((F.actual_marked_frameGamma_smooth p i 1 0).neg).div_const 2
  have S := actual_native_spin_quaternion_action_is_smooth Aₛ u AP AV H j
  have D : ContDiffOn ℝ ∞ (fun y=>actualNativeSpinPartial i u y j) U :=
    (((H j).fderiv_of_isOpen (A.chart p).open_target (by simp)).clm_apply contDiffOn_const)
  change ContDiffOn ℝ ∞ (fun y=>actualNativeSpinPartial i u y j+writtenSpinConnection (L y) (u y) j) U
  exact D.add (S.congr (fun y _=> (congrFun (actual_native_spin_connection_quaternion_action (L y) (u y)) j).symm))

theorem actual_marked_chartDirac_smooth
    (F : ActualC30RMarkedSpinLift A) (p : M) (u : SpaceModel→Spin)
    (H : ∀ a,ContDiffOn ℝ ∞ (fun y=>u y a) (A.chart p).target) (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun y=>F.chartDirac p u y j) (A.chart p).target := by
  let U := (A.chart p).target
  have G (i : Ix3) : ContDiffOn ℝ ∞
      (fun y=>clV (actualMarkedFrameRow (F.coframe p y) i) (F.frameSpinCov p i u y) j) U := by
    let K : SpaceModel→NativeSpinQuaternion := fun y=>(0,actualMarkedFrameRow (F.coframe p y) i)
    have C := actual_native_spin_quaternion_action_is_smooth K (F.frameSpinCov p i u)
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : SpaceModel=>(0:ℝ)) U)
      (F.markedInverseFrame_smooth p i) (F.actual_marked_frameSpinCov_smooth p u H i) j
    apply C.congr
    intro y _
    simp [K,nativeSpinQAction]
  change ContDiffOn ℝ ∞ (fun y=>(∑ i,clV (actualMarkedFrameRow (F.coframe p y) i)
    (F.frameSpinCov p i u y)) j) U
  simp only [Finset.sum_apply]
  exact ContDiffOn.sum (fun i _=>G i)

theorem physicalDirac_preserves_actual_smoothness (F : ActualC30RMarkedSpinLift A)
    {s : ∀ x,F.PhysicalFiber x} (H : F.SmoothSection s)
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k)) :
    F.SmoothSection (F.physicalDirac s) := by
  intro p a
  exact (F.actual_marked_chartDirac_smooth p (F.writtenSection s p) (H p) a).congr
    (fun y hy=>congrFun (F.physicalDirac_writtenSection_is_actual_written_operator s smooth (F.smooth_is_C1 H) p hy) a)

theorem physicalDirac_does_not_expand_support (F : ActualC30RMarkedSpinLift A)
    (s : ∀ x,F.PhysicalFiber x) :
    F.sectionSupport (F.physicalDirac s)⊆F.sectionSupport s := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra H
  let e := A.chart x
  let y := e x
  let u := F.writtenSection s x
  have p := A.memSource x
  have ey := e.map_source p
  have c : ContinuousAt e.symm y :=
    e.symm.continuousOn.continuousAt (e.open_target.mem_nhds ey)
  have cv : Tendsto e.symm (𝓝 y) (𝓝 x) := by
    have I : e.symm y=x := e.left_inv p
    rw [←I]
    exact c.tendsto
  have P : ∀ᶠ z in 𝓝 x,z∈(F.sectionSupport s)ᶜ := isOpen_compl_iff.mpr isClosed_closure |>.eventually_mem H
  have U : u=ᶠ[𝓝 y](fun _=>0) := by
    filter_upwards [cv.eventually P,e.open_target.eventually_mem ey] with z hz hzt
    have S : s (e.symm z)=F.realZero (e.symm z) :=
      not_ne_iff.mp (fun k=>hz (subset_closure k))
    unfold u writtenSection
    rw [dite_eq_left hzt,S]
    let pz : WrittenChart A (e.symm z) := ⟨x,e.map_target hzt⟩
    exact F.read_realZero pz
  have W (i : Ix3) : actualNativeSpinPartial i u y=0 := by
    funext a
    have C : (fun z=>u z a)=ᶠ[𝓝 y](fun _ : SpaceModel=>(0:ℂ)) := U.mono (fun z hz=>congrFun hz a)
    unfold actualNativeSpinPartial
    rw [C.fderiv_eq,(hasFDerivAt_const (0:ℂ) y).fderiv]
    rfl
  have zero : F.chartDirac x u y=0 := by
    unfold chartDirac frameSpinCov
    simp [W,U.self_of_nhds,writtenSpinConnection,clV,cl]
  apply hx
  change F.write ⟨x,p⟩ (F.chartDirac x u y)=F.realZero x
  rw [zero]
  rfl

#print axioms actual_marked_frameGamma_smooth
#print axioms physicalDirac_preserves_actual_smoothness
#print axioms physicalDirac_does_not_expand_support
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford