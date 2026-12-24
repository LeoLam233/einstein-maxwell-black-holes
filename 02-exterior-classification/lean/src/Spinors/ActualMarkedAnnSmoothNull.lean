import integration_tod3.SpinActualMarkedOrientationDirac
import integration_tod3.SpinActualMarkedAnnihilatorNative
import integration_tod3.SpinActualNativeWeakToNull

/-! The physical marked annihilator in any coordinate hand is
the same native weak Dirac problem. We test with the same
compact support and exact unitary constant rotation, invoke
the native scalar-principal regularity, and return the same
a.e. representative to the physical chart. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinWeak
open scoped Topology ContDiff BigOperators Matrix NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

theorem actual_native_spin_test_full_support_compact
    {U : Set SpaceModel} {w : SpaceModel→Spin} (ht : ActualNativeSpinTest U w) :
    IsCompact (tsupport w) ∧ tsupport w⊆U := by
  let K := ⋃ a : Fin 2,tsupport (fun y=>w y a)
  have C : IsCompact K := isCompact_iUnion (fun a=>(ht a).2.1)
  have R : tsupport w⊆K := by
    apply closure_minimal _ (isClosed_iUnion_of_finite (fun _=>isClosed_tsupport _))
    intro y hy
    by_contra H
    apply hy
    funext a
    exact not_ne_iff.mp (fun e=>H (mem_iUnion.mpr ⟨a,subset_closure e⟩))
  exact ⟨C.of_isClosed_subset (isClosed_tsupport _) R,R.trans (iUnion_subset (fun a=>(ht a).2.2))⟩

theorem actual_native_spin_constant_action_compact_support
    (q : NativeSpinQuaternion) (w : SpaceModel→Spin) :
    tsupport (fun y=>nativeSpinQAction q (w y))⊆tsupport w := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro y hy
  by_contra H
  have E : w y=0 := not_ne_iff.mp (fun h=>H (subset_closure h))
  apply hy
  change nativeSpinQAction q (w y)=0
  rw [E]
  funext a
  fin_cases a <;> simp [nativeSpinQAction,clV,cl]

theorem actual_native_spin_hRe_real_smul_right (r : ℝ) (u w : Spin) :
    hRe u (r • w)=r*hRe u w := by
  simp only [hRe,Pi.smul_apply,Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_marked_weak_equals_native_weak_in_constant_orientation
    (F : ActualC30RMarkedSpinLift A) (p : M)
    {U : Set SpaceModel} (O : IsOpen U) (T : U⊆(A.chart p).target)
    (σ : ℝ) (hs : σ=1 ∨ σ= -1)
    (sym : ∀ y∈(A.chart p).target,∀ a b,A.metric p y a b=A.metric p y b a)
    (pos : ∀ y∈(A.chart p).target,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (marked : EqOn (F.coframe p) (fun y=>actualPhysicalOrientedSpinCoframe σ (A.metric p y)) U)
    (u : SpaceModel→Spin)
    (ann : ∀ w : SpaceModel→Spin,(∀ a,ContDiffOn ℝ ∞ (fun y=>w y a) (A.chart p).target)→
      IsCompact (tsupport w)→tsupport w⊆(A.chart p).target→
      (∫ y,actualHorizontalChartDensity (A.metric p) y*hRe (u y) (F.chartDirac p w y))=0) :
    let q := actualSpinSignQuaternion σ
    let v := fun y=>nativeSpinQAction (nativeSpinQConj q) (u y)
    ∀ w,ActualNativeSpinTest U w→
      (∫ y,actualHorizontalChartDensity (A.metric p) y*hRe (v y) (actualNativeCovariantDirac (A.metric p) w y))=0 := by
  let q := actualSpinSignQuaternion σ
  let v := fun y=>nativeSpinQAction (nativeSpinQConj q) (u y)
  let h := A.metric p
  let d := actualHorizontalChartDensity h
  have Q : nativeSpinQNorm q=1 := (actual_spin_sign_quaternion_reads_oriented_rotation σ hs).1
  have σ0 : σ≠0 := by rcases hs with h|h <;> rw [h] <;> norm_num
  change ∀ w,ActualNativeSpinTest U w→
    (∫ y,d y*hRe (v y) (actualNativeCovariantDirac h w y))=0
  intro w hw
  let z := fun y=>nativeSpinQAction q (w y)
  obtain ⟨K,contained⟩ := actual_native_spin_test_full_support_compact hw
  have P := actual_native_spin_constant_action_compact_support q w
  have Z (a : Fin 2) : ContDiffOn ℝ ∞ (fun y=>z y a) (A.chart p).target :=
    actual_native_spin_quaternion_action_is_smooth (fun _=>q) w contDiffOn_const
      (fun _=>contDiffOn_const) (fun j=>(hw j).1.contDiffOn) a
  have I := ann z Z (K.of_isClosed_subset (isClosed_tsupport _) P) (P.trans (contained.trans T))
  have eq (y : SpaceModel) : d y*hRe (u y) (F.chartDirac p z y)=
      σ*(d y*hRe (v y) (actualNativeCovariantDirac h w y)) := by
    by_cases hy : y∈U
    · have E := F.actual_marked_Dirac_matches_native_in_constant_orientation_germ p (T hy) σ hs sym pos
        ((O.eventually_mem hy).mono (fun _ hy=>marked hy)) w
        (fun j=>(hw j).1.differentiable (by simp) y)
      change F.chartDirac p z y=σ • nativeSpinQAction q (actualNativeCovariantDirac h w y) at E
      have R : nativeSpinQAction q (v y)=u y := (actual_c30r_spin_quaternion_inverse_action q Q (u y)).1
      rw [E,actual_native_spin_hRe_real_smul_right,←R,actual_native_spin_quaternion_real_pair,Q,one_mul]
      ring
    · have N : F.chartDirac p z y=0 := F.actual_marked_chartDirac_off_written_support p z
        (fun e=>hy (contained (P e)))
      have N' : actualNativeCovariantDirac h w y=0 :=
        actual_native_spin_Dirac_true_test_zero h w y (fun a e=>hy ((hw a).2.2 e))
      simp [N,N',hRe]
  change (∫ y,d y*hRe (u y) (F.chartDirac p z y))=0 at I
  rw [integral_congr_ae (ae_of_all _ eq),integral_const_mul] at I
  exact (mul_eq_zero.mp I).resolve_left σ0

theorem actual_marked_weak_has_same_smooth_physical_null_representative
    (F : ActualC30RMarkedSpinLift A) (p : M)
    {U : Set SpaceModel} (O : IsOpen U) (T : U⊆(A.chart p).target) {x : SpaceModel} (xU : x∈U)
    (σ : ℝ) (hs : σ=1 ∨ σ= -1)
    (sym : ∀ y∈(A.chart p).target,∀ a b,A.metric p y a b=A.metric p y b a)
    (pos : ∀ y∈(A.chart p).target,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (marked : EqOn (F.coframe p) (fun y=>actualPhysicalOrientedSpinCoframe σ (A.metric p y)) U)
    (u : SpaceModel→Spin)
    (uL : ActualNativeSpinLocalL2 U (fun y=>nativeSpinQAction (nativeSpinQConj (actualSpinSignQuaternion σ)) (u y)))
    (ann : ∀ w : SpaceModel→Spin,(∀ a,ContDiffOn ℝ ∞ (fun y=>w y a) (A.chart p).target)→
      IsCompact (tsupport w)→tsupport w⊆(A.chart p).target→
      (∫ y,actualHorizontalChartDensity (A.metric p) y*hRe (u y) (F.chartDirac p w y))=0) :
    ∃ (V : Set SpaceModel) (q : SpaceModel→Spin),IsOpen V ∧ x∈V ∧ V⊆U ∧
      (∀ a,ContDiffOn ℝ ∞ (fun y=>q y a) V) ∧
      q=ᵐ[(MeasureTheory.volume : Measure SpaceModel).restrict V] u ∧
      ∀ y∈V,F.chartDirac p q y=0 := by
  let L := actualSpinSignQuaternion σ
  let v := fun y=>nativeSpinQAction (nativeSpinQConj L) (u y)
  have S := F.actual_marked_weak_equals_native_weak_in_constant_orientation p O T σ hs sym pos marked u ann
  obtain ⟨V,w,VO,xV,VU,wC,wA,w0⟩ := actual_native_weak_Dirac_has_smooth_null_representative
    U O (A.metric p) x xU (fun i j=>(A.metricSmooth p i j).mono T)
    (fun y hy=>sym y (T hy)) (fun y hy=>pos y (T hy)) v uL S
  let q := fun y=>nativeSpinQAction L (w y)
  have L₁ : nativeSpinQNorm L=1 := (actual_spin_sign_quaternion_reads_oriented_rotation σ hs).1
  refine ⟨V,q,VO,xV,VU,fun a=>actual_native_spin_quaternion_action_is_smooth (fun _=>L) w
    contDiffOn_const (fun _=>contDiffOn_const) wC a,?_,?_⟩
  · filter_upwards [wA] with y hy
    change nativeSpinQAction L (w y)=u y
    rw [hy]
    exact (actual_c30r_spin_quaternion_inverse_action L L₁ (u y)).1
  · intro y hy
    have UY := VU hy
    have R := F.actual_marked_Dirac_matches_native_in_constant_orientation_germ p (T UY) σ hs sym pos
      ((O.eventually_mem UY).mono (fun _ h=>marked h)) w
      (fun a=>((wC a y hy).contDiffAt (VO.mem_nhds hy)).differentiableAt (by simp))
    change F.chartDirac p q y=0
    change F.chartDirac p q y=σ • nativeSpinQAction L (actualNativeCovariantDirac (A.metric p) w y) at R
    rw [R,w0 y hy]
    simp [nativeSpinQAction,clV,cl]

#print axioms actual_marked_weak_equals_native_weak_in_constant_orientation
#print axioms actual_marked_weak_has_same_smooth_physical_null_representative
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford