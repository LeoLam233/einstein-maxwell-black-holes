import integration_tod3.SpinActualGrowingRimSameMarkedCurrent
import integration_tod3.SpinActualNativeGrowingTest

/-! Construct the growing test itself on the original marked spin
bundle. The noncompact support is closed in the actual manifold:
its closure stays in the same genuine tail by the marked buffer.
This is not a compact chart-extension argument applied to infinity. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry SpinEnd
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

namespace ActualC30RMarkedSpinLift

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_arbitrary_closed_tail_chart_test_extends_as_smooth_physical_spinor (F : ActualC30RMarkedSpinLift A)
    (p : M) (z : SpaceModel→Spin)
    (trans : ∀ q r,ContDiffOn ℝ ∞ (A.transition q r)
      ((A.chart q).target∩(A.chart q).symm ⁻¹' (A.chart r).source))
    (smooth : ∀ i,ContDiffOn ℝ ∞ (fun y=>z y i) (A.chart p).target)
    (K : Set M) (KC : IsClosed K) (Ksub : K⊆(A.chart p).source)
    (cover : (A.chart p).symm '' tsupport z⊆K) :
    ∀ q i,ContDiffOn ℝ ∞ (fun y=>F.writtenSection (F.testInsertedFromRealChart p z) q y i)
      (A.chart q).target := by
  let P := A.chart p
  intro q i y hy
  let Q := A.chart q
  let U := Q.target∩Q.symm ⁻¹' P.source
  let V := P.target∩P.symm ⁻¹' Q.source
  let T := A.transition q p
  have Uo : IsOpen U := Q.symm.continuousOn.isOpen_inter_preimage Q.open_target P.open_source
  by_cases h : Q.symm y∈P.source
  · have IN : MapsTo T U V := by
      intro w hw
      refine ⟨P.map_source hw.2,?_⟩
      change P.symm (P (Q.symm w))∈Q.source
      rw [P.left_inv hw.2]
      exact Q.map_target hw.1
    let qq := fun w=>F.lift p q (Q.symm w)
    have germ (w : SpaceModel) (hw : w∈U) : P.symm (T w)=Q.symm w :=
      P.left_inv hw.2
    have Cs : ContDiffOn ℝ ∞ (fun w=>(qq w).1) U :=
      ((F.smoothScalar p q).comp (trans q p) IN).congr (fun w hw=>by
        change (F.lift p q (Q.symm w)).1=(F.lift p q (P.symm (T w))).1
        rw [germ w hw])
    have Cv (j : Ix3) : ContDiffOn ℝ ∞ (fun w=>(qq w).2 j) U :=
      ((F.smoothVector p q j).comp (trans q p) IN).congr (fun w hw=>by
        change (F.lift p q (Q.symm w)).2 j=(F.lift p q (P.symm (T w))).2 j
        rw [germ w hw])
    have Cz (j : Fin 2) : ContDiffOn ℝ ∞ (fun w=>z (T w) j) U :=
      (smooth j).comp (trans q p) (fun _ hw=>(IN hw).1)
    have A₀ := actual_native_spin_quaternion_action_is_smooth qq (z ∘ T) Cs Cv Cz i
    have H : ContDiffOn ℝ ∞ (fun w=>F.writtenSection (F.testInsertedFromRealChart p z) q w i) U :=
      A₀.congr (fun w hw=>congrFun (F.inserted_test_actual_overlap p q z w hw.1 hw.2) i)
    exact ((H y ⟨hy,h⟩).contDiffAt (Uo.mem_nhds ⟨hy,h⟩)).contDiffWithinAt
  · let W := Q.target∩Q.symm ⁻¹' Kᶜ
    have Wo : IsOpen W := Q.symm.continuousOn.isOpen_inter_preimage Q.open_target KC.isOpen_compl
    have Wy : y∈W := ⟨hy,fun E=>h (Ksub E)⟩
    have H : (fun w=>F.writtenSection (F.testInsertedFromRealChart p z) q w i)=ᶠ[𝓝 y](fun _=> (0:ℂ)) :=
      (Wo.eventually_mem Wy).mono (fun w hw=>congrFun (F.actual_insert_test_zero_off_physical_support p z q w
        hw.1 (fun e=>hw.2 (cover e))) i)
    exact ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : SpaceModel=>(0:ℂ)) y).congr_of_eventuallyEq H).contDiffWithinAt


theorem actual_insert_chart_sectionSupport_subset_closed_tail
    (F : ActualC30RMarkedSpinLift A) (p : M) (z : SpaceModel→Spin)
    (K : Set M) (KC : IsClosed K) (cover : (A.chart p).symm '' tsupport z⊆K) :
    F.sectionSupport (F.testInsertedFromRealChart p z)⊆K := by
  unfold sectionSupport
  apply closure_minimal ?_ KC
  intro x hx
  by_contra hk
  apply hx
  unfold testInsertedFromRealChart
  by_cases h : x∈(A.chart p).source
  · rw [dite_eq_left h]
    have Z : z (A.chart p x)=0 := by
      by_contra bad
      exact hk (cover ⟨A.chart p x,subset_closure bad,(A.chart p).left_inv h⟩)
    rw [Z]
    let c : WrittenChart A x := ⟨p,h⟩
    apply (F.chartEquiv c).injective
    change F.read c (F.write c 0)=F.read c (F.realZero x)
    rw [F.read_write_in_own_chart,F.read_realZero]
  · rw [dite_eq_right h]

def actualGrowingEndCoordinateCutoff (R : ℝ) (y : SpaceModel) : ℝ :=
  Real.smoothTransition (‖y‖^2-R^2)

theorem actualGrowingEndCoordinateCutoff_smooth (R : ℝ) :
    ContDiff ℝ ∞ (actualGrowingEndCoordinateCutoff R) :=
  Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const)

theorem actualGrowingEndCoordinateCutoff_zero
    (R : ℝ) (y : SpaceModel) (bound : ‖y‖≤R) :
    actualGrowingEndCoordinateCutoff R y=0 := by
  unfold actualGrowingEndCoordinateCutoff
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) bound 2))

theorem actualGrowingEndCoordinateCutoff_far_germ
    {R : ℝ} {y : SpaceModel} (bound : R^2+1<‖y‖^2) :
    actualGrowingEndCoordinateCutoff R=ᶠ[𝓝 y](fun _=>1) := by
  have U : IsOpen {z : SpaceModel|R^2+1<‖z‖^2} :=
    isOpen_lt continuous_const (continuous_norm.pow 2)
  filter_upwards [U.eventually_mem bound] with z hz
  exact Real.smoothTransition.one_of_one_le (by
    change R^2+1<‖z‖^2 at hz
    linarith only [hz])

theorem actual_original_growing_seed_on_same_marked_bundle
    {I : Type*} [Fintype I] [ChartedSpace SpaceModel M]
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (i : I) (p : M) (σ R : ℝ) (hσ : σ=1 ∨ σ= -1) (Λ : SpaceModel→ℝ)
    (Λs : ContDiffOn ℝ ∞ Λ (A.chart p).target)
    (trans : ∀ q r,ContDiffOn ℝ ∞ (A.transition q r)
      ((A.chart q).target∩(A.chart q).symm ⁻¹' (A.chart r).source))
    (T : D.tail i⊆(A.chart p).source)
    (tail : ∀ y : SpaceModel,R≤‖y‖→y∈(A.chart p).target ∧
      (A.chart p).symm y∈D.tail i ∧ 1<D.depth i ((A.chart p).symm y)) :
    let ψ₀ := F.testInsertedFromRealChart p (fun y=>nativeSpinQAction (actualSpinSignQuaternion σ)
      (actualNativeGrowingSpinCut (actualGrowingEndCoordinateCutoff R) Λ y))
    F.SmoothSection ψ₀ ∧ F.sectionSupport ψ₀⊆D.tail i ∧
      ∀ y∈(A.chart p).target,R^2+1<‖y‖^2→
        SpinEnd.markedSpinWrittenUnoriented F ψ₀ p σ=ᶠ[𝓝 y] actualNativeGrowingSpin Λ := by
  intro ψ₀
  let z := fun y=>nativeSpinQAction (actualSpinSignQuaternion σ)
    (actualNativeGrowingSpinCut (actualGrowingEndCoordinateCutoff R) Λ y)
  let K := closure {x : M|x∈D.tail i ∧ 1<D.depth i x}
  have Ksource : K⊆(A.chart p).source := (D.buffer i).trans T
  have zS (a : Fin 2) : ContDiffOn ℝ ∞ (fun y=>z y a) (A.chart p).target := by
    apply actual_native_spin_quaternion_action_is_smooth
      (fun _=>actualSpinSignQuaternion σ) _ contDiffOn_const (fun _=>contDiffOn_const)
    intro j
    exact (Complex.ofRealCLM.contDiff.comp (actualGrowingEndCoordinateCutoff_smooth R)).contDiffOn.mul
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn Λs).mul contDiffOn_const)
  have zU : tsupport z⊆{y | R≤‖y‖} := by
    apply closure_minimal ?_ (isClosed_le continuous_const continuous_norm)
    intro y hy
    by_contra N
    have K0 := actualGrowingEndCoordinateCutoff_zero R y ((lt_of_not_ge N).le)
    apply hy
    simp [z,actualNativeGrowingSpinCut,K0,nativeSpinQAction,clV,cl]
  have Q : (A.chart p).symm '' tsupport z⊆K := by
    rintro y ⟨u,hu,rfl⟩
    exact subset_closure (tail u (zU hu)).2
  refine ⟨F.actual_arbitrary_closed_tail_chart_test_extends_as_smooth_physical_spinor p z trans zS K isClosed_closure
    Ksource Q,(F.actual_insert_chart_sectionSupport_subset_closed_tail p z K isClosed_closure Q).trans (D.buffer i),?_⟩
  intro y hy yr
  filter_upwards [(A.chart p).open_target.eventually_mem hy,actualGrowingEndCoordinateCutoff_far_germ yr] with u hu hcut
  have H := F.inserted_test_reads_in_original_chart p z hu
  unfold SpinEnd.markedSpinWrittenUnoriented
  change nativeSpinQAction (nativeSpinQConj (actualSpinSignQuaternion σ))
    (F.writtenSection (F.testInsertedFromRealChart p z) p u)=_
  rw [H]
  unfold z
  rw [(actual_c30r_spin_quaternion_inverse_action _ (actual_spin_sign_quaternion_reads_oriented_rotation σ hσ).1 _).2]
  simp [actualNativeGrowingSpinCut,hcut]

#print axioms actual_arbitrary_closed_tail_chart_test_extends_as_smooth_physical_spinor
#print axioms actual_insert_chart_sectionSupport_subset_closed_tail
#print axioms actual_original_growing_seed_on_same_marked_bundle
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford