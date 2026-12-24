import integration_tod3.SpinActualNativePhysicalFibre

/-! Compact true chart tests are legitimate smooth sections on the
physical spinor bundle. This permits the distributional Dirac equation
to be tested in each native coordinate box with arbitrary local tests,
without an additional compatibility premise on the annihilator. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

theorem actual_native_spin_quaternion_action_is_smooth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (q : E→NativeSpinQuaternion) (z : E→Spin)
    (qs : ContDiffOn ℝ ∞ (fun y=>(q y).1) U)
    (qv : ∀ i,ContDiffOn ℝ ∞ (fun y=>(q y).2 i) U)
    (zs : ∀ i,ContDiffOn ℝ ∞ (fun y=>z y i) U) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun y=>nativeSpinQAction (q y) (z y) i) U := by
  have K : ContDiffOn ℝ ∞ (fun y=>((q y).1:ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn qs
  have K' (j : Ix3) : ContDiffOn ℝ ∞ (fun y=>((q y).2 j:ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (qv j)
  have C (j : Ix3) (i : Fin 2) : ContDiffOn ℝ ∞ (fun y=>cl j (z y) i) U := by
    fin_cases j <;> fin_cases i <;> simp [cl] <;>
      first | exact zs _ | exact (zs _).neg |
        exact contDiffOn_const.mul (zs _) | exact (contDiffOn_const.mul (zs _)).neg
  simp only [nativeSpinQAction,clV,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact (K.mul (zs i)).add ((((K' 0).mul (C 0 i)).add ((K' 1).mul (C 1 i))).add ((K' 2).mul (C 2 i)))

namespace ActualC30RPhysicalSpinLift

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

def realZero (F : ActualC30RPhysicalSpinLift A) (x : M) : F.PhysicalFiber x :=
  F.write ⟨x,A.memSource x⟩ 0

theorem read_realZero (F : ActualC30RPhysicalSpinLift A) {x : M} (p : WrittenChart A x) :
    F.read p (F.realZero x)=0 := by
  change nativeSpinQAction (F.lift x p.val x) 0=0
  funext i
  fin_cases i <;> simp [nativeSpinQAction,clV,cl]

def writtenSection (F : ActualC30RPhysicalSpinLift A)
    (s : ∀ x,F.PhysicalFiber x) (p : M) (y : SpaceModel) : Spin := by
  classical
  exact if hy : y∈(A.chart p).target then
    F.read ⟨p,(A.chart p).map_target hy⟩ (s ((A.chart p).symm y))
  else 0

def testInsertedFromRealChart (F : ActualC30RPhysicalSpinLift A)
    (p : M) (z : SpaceModel→Spin) (x : M) : F.PhysicalFiber x := by
  classical
  exact if h : x∈(A.chart p).source then F.write ⟨p,h⟩ (z (A.chart p x)) else F.realZero x

theorem inserted_test_reads_in_original_chart (F : ActualC30RPhysicalSpinLift A)
    (p : M) (z : SpaceModel→Spin) :
    EqOn (F.writtenSection (F.testInsertedFromRealChart p z) p) z (A.chart p).target := by
  intro y hy
  unfold writtenSection testInsertedFromRealChart
  rw [dite_eq_left hy,dite_eq_left ((A.chart p).map_target hy)]
  let c : WrittenChart A ((A.chart p).symm y) := ⟨p,(A.chart p).map_target hy⟩
  exact (F.read_write_in_own_chart c _).trans (congrArg z ((A.chart p).right_inv hy))

theorem inserted_test_actual_overlap (F : ActualC30RPhysicalSpinLift A)
    (p q : M) (z : SpaceModel→Spin) (y : SpaceModel)
    (hy : y∈(A.chart q).target) (h : (A.chart q).symm y∈(A.chart p).source) :
    F.writtenSection (F.testInsertedFromRealChart p z) q y=
      nativeSpinQAction (F.lift p q ((A.chart q).symm y)) (z (A.transition q p y)) := by
  unfold writtenSection testInsertedFromRealChart
  rw [dite_eq_left hy,dite_eq_left h]
  rfl

theorem actual_insert_test_zero_off_physical_support (F : ActualC30RPhysicalSpinLift A)
    (p : M) (z : SpaceModel→Spin) (q : M) (y : SpaceModel)
    (hy : y∈(A.chart q).target)
    (h : (A.chart q).symm y∉(A.chart p).symm '' tsupport z) :
    F.writtenSection (F.testInsertedFromRealChart p z) q y=0 := by
  by_cases V : (A.chart q).symm y∈(A.chart p).source
  · have Y : z (A.transition q p y)=0 := by
      by_contra H
      have A₀ : A.transition q p y∈tsupport z := subset_closure H
      exact h ⟨A.transition q p y,A₀,(A.chart p).left_inv V⟩
    rw [F.inserted_test_actual_overlap p q z y hy V,Y]
    funext i
    fin_cases i <;> simp [nativeSpinQAction,clV,cl]
  · unfold writtenSection testInsertedFromRealChart
    rw [dite_eq_left hy,dite_eq_right V]
    let c : WrittenChart A ((A.chart q).symm y) := ⟨q,(A.chart q).map_target hy⟩
    exact F.read_realZero c

theorem actual_arbitrary_compact_chart_test_extends_as_smooth_physical_spinor
    [T2Space M] (F : ActualC30RPhysicalSpinLift A)
    (p : M) (z : SpaceModel→Spin)
    (trans : ∀ q r,ContDiffOn ℝ ∞ (A.transition q r)
      ((A.chart q).target∩(A.chart q).symm ⁻¹' (A.chart r).source))
    (smooth : ∀ i,ContDiffOn ℝ ∞ (fun y=>z y i) (A.chart p).target)
    (compact : IsCompact (tsupport z)) (inTarget : tsupport z⊆(A.chart p).target) :
    ∀ q i,ContDiffOn ℝ ∞ (fun y=>F.writtenSection (F.testInsertedFromRealChart p z) q y i)
      (A.chart q).target := by
  let P := A.chart p
  let K := P.symm '' tsupport z
  have KC : IsCompact K := compact.image_of_continuousOn (P.symm.continuousOn.mono inTarget)
  have Ksub : K⊆P.source := by
    intro x hx
    obtain ⟨y,hy,e⟩ := hx
    exact e ▸ P.map_target (inTarget hy)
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
    have Wo : IsOpen W := Q.symm.continuousOn.isOpen_inter_preimage Q.open_target KC.isClosed.isOpen_compl
    have Wy : y∈W := ⟨hy,fun E=>h (Ksub E)⟩
    have H : (fun w=>F.writtenSection (F.testInsertedFromRealChart p z) q w i)=ᶠ[𝓝 y](fun _=> (0:ℂ)) :=
      (Wo.eventually_mem Wy).mono (fun w hw=>congrFun (F.actual_insert_test_zero_off_physical_support p z q w
        hw.1 hw.2) i)
    exact ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : SpaceModel=>(0:ℂ)) y).congr_of_eventuallyEq H).contDiffWithinAt

#print axioms actual_native_spin_quaternion_action_is_smooth
#print axioms inserted_test_reads_in_original_chart
#print axioms actual_arbitrary_compact_chart_test_extends_as_smooth_physical_spinor
end ActualC30RPhysicalSpinLift
end
end EMClassification.Tod3.SpinClifford
