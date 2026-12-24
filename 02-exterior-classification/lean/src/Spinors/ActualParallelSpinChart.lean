import integration_tod3.SpinActualParallelSpinNorm
import integration_tod3.SpinActualParallelScalarConnected
import integration_tod3.SpinActualCubeUniformSobolev

/-! C30R L5005–13: chartwise actual complex parallel fields on one
connected physical region. The zero and strict positivity alternatives
are for the same global spin norm, with no fixed trivialization. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter SpinCompactness
open scoped Topology
noncomputable section

structure ActualParallelSpinChart {X : Type*} [TopologicalSpace X]
    (u : X→ℝ) (x : X) where
  W : Set X
  openW : IsOpen W
  xW : x∈W
  r : X→CubePoint
  box : Set CubePoint
  convexBox : Convex ℝ box
  into : ∀ y∈W,r y∈box
  q : CubePoint→Spin
  Z : CubePoint→Fin 2→CubePoint→L[ℝ] ℂ
  E : CubePoint→Tangent
  V : CubePoint→CubePoint→Tangent
  γ : CubePoint→CubePoint→Tangent
  same : ∀ y∈W,u y=sqSpin (q (r y))
  smooth : ∀ p∈box,∀ i,HasFDerivAt (fun z=>q z i) (Z p i) p
  hEc : ∀ (i : Fin 3),Continuous (fun (p : CubePoint)=>E p i)
  hVc : ∀ (v : CubePoint) (i : Fin 3),Continuous (fun (p : CubePoint)=>V p v i)
  parallel : ∀ p∈box,∀ v,(fun i=>Z p i v)=
    -writtenSpinConnection (γ p v) (q p)-(1/2:ℂ) • clV (E p) (clV (V p v) (q p))

theorem actual_parallel_same_bundle_amplitude_alternative {X : Type*}
    [TopologicalSpace X] [PreconnectedSpace X] (u : X→ℝ) (uc : Continuous u)
    (charts : ∀ x,Nonempty (ActualParallelSpinChart u x)) :
    (∀ x,u x=0) ∨ (∀ x,0<u x) := by
  have un (x : X) : 0≤u x := by
    obtain ⟨C⟩ := charts x
    rw [C.same x C.xW,sqSpin,hRe]
    nlinarith only [sq_nonneg (C.q (C.r x) 0).re,sq_nonneg (C.q (C.r x) 0).im,
      sq_nonneg (C.q (C.r x) 1).re,sq_nonneg (C.q (C.r x) 1).im]
  refine actual_parallel_scalar_connected_alternative u uc un (fun x x0=>?_ )
  obtain ⟨C⟩ := charts x
  let A := fun p v=>dot (C.E p) (C.V p v)
  have ac (v : CubePoint) : Continuous (fun p=>A p v) := by
    unfold A dot
    exact (((C.hEc 0).mul (C.hVc v 0)).add ((C.hEc 1).mul (C.hVc v 1))).add
      ((C.hEc 2).mul (C.hVc v 2))
  have H (p : CubePoint) (hp : p∈C.box) :=
    actual_written_parallel_scalar_from_spin C.q p (C.Z p) (C.smooth p hp)
      (C.E p) (C.V p) (C.γ p) (C.parallel p hp)
  refine ⟨C.W,C.openW.mem_nhds C.xW,?_⟩
  intro y hy
  have Q := actual_parallel_scalar_convex_chart C.box C.convexBox
    (fun p=>sqSpin (C.q p)) A ac (fun p hp=>(H p hp).1)
    (fun p hp=>(H p hp).2) (C.into x C.xW) (C.into y hy)
  rw [C.same y hy]
  exact Q.2 ((C.same x C.xW).symm.trans x0)

#print axioms actual_parallel_same_bundle_amplitude_alternative
end
end EMClassification.Tod3.SpinClifford
