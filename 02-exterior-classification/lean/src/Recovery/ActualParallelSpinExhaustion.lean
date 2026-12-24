import integration_tod3.RecoveryActualPhysicalSpinAgreement

/-! From the manuscript's local nonzero parallel limits on an
exhaustion, choose a common unit base value and glue one actual
physical parallel spinor; the choice of containing set disappears
in every chart germ. -/
namespace EMClassification.Tod3.Recovery
open Set Filter SpinClifford PairedGeometry
open scoped Manifold Topology ContDiff
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M]
  [IsManifold CutModel 1 M]

omit [IsManifold CutModel 1 M] in
theorem actual_fixed_spin_global_from_nested_connected
    (A : ActualFixedPhysicalSpinFrames (M:=M)) (D : Set M)
    (U : ℕ→Set M) (Uo : ∀ n,IsOpen (U n))
    (Uc : ∀ n,PreconnectedSpace (U n))
    (directions : Monotone U) (UD : ∀ n,U n⊆D) (cover : D⊆⋃ n,U n)
    (b : M) (base : ∀ n,b∈U n)
    (z : ∀ n,ActualFixedParallelSeed A (U n)) :
    Nonempty (ActualFixedParallelSeed A D) := by
  classical
  let w (n : ℕ) := ((z n).alignAtBase (Uo n) b (base n)).val
  have hbase (n : ℕ) : (w n).spinor b (extChartAt CutModel b b)=nativeSpinReference :=
    ((z n).alignAtBase (Uo n) b (base n)).prop
  have one (n m : ℕ) (hmn : n≤m) (x : M) (hx : x∈U n) (p : M)
      (hp : x∈(extChartAt CutModel p).source) :
      (w n).spinor p (extChartAt CutModel p x)=(w m).spinor p (extChartAt CutModel p x) := by
    let _ : PreconnectedSpace (U n) := Uc n
    exact actual_fixed_parallel_seeds_agree_on_connected_overlap (U:=U n) (w n) (w m)
      (Uo n) Subset.rfl (directions hmn) ⟨b,base n⟩ ((hbase n).trans (hbase m).symm) x hx p hp
  let n (x : M) : ℕ := if h : x∈D then Classical.choose (mem_iUnion.mp (cover h)) else 0
  have use (x : M) (hx : x∈D) : x∈U (n x) := by
    unfold n
    rw [dite_eq_left hx]
    exact Classical.choose_spec (mem_iUnion.mp (cover hx))
  let f : M→SpaceModel→Spin := fun p y=>(w (n ((extChartAt CutModel p).symm y))).spinor p y
  have reads (p : M) (k : ℕ) (y : SpaceModel) (hy : y∈actualSpinSeedTarget (U k) p) :
      f p y=(w k).spinor p y := by
    let e := extChartAt CutModel p
    let x := e.symm y
    have hx : x∈D := UD k hy.2
    have xj : x∈U (n x) := use x hx
    have hs : x∈e.source := e.map_target hy.1
    change (w (n x)).spinor p y=(w k).spinor p y
    obtain h | h := le_total (n x) k
    · have K := one (n x) k h x xj p hs
      change (w (n x)).spinor p (e x)=(w k).spinor p (e x) at K
      rwa [e.right_inv hy.1] at K
    · have K := one k (n x) h x hy.2 p hs
      change (w k).spinor p (e x)=(w (n x)).spinor p (e x) at K
      rw [e.right_inv hy.1] at K
      exact K.symm
  have choice (p : M) (y : SpaceModel) (hy : y∈actualSpinSeedTarget D p) :
      ∃ k,y∈actualSpinSeedTarget (U k) p :=
    ⟨n ((extChartAt CutModel p).symm y),hy.1,use _ hy.2⟩
  refine ⟨{ spinor := f, smooth := ?_, unit := ?_, par := ?_, transition := ?_ }⟩
  · intro p i y hy
    obtain ⟨k,hk⟩ := choice p y hy
    have N : ∀ᶠ x in 𝓝 y,x∈actualSpinSeedTarget (U k) p :=
      (actual_spin_seed_target_open (U k) (Uo k) p).mem_nhds hk
    have J : (fun x=>f p x i)=ᶠ[𝓝 y](fun x=>(w k).spinor p x i) :=
      N.mono (fun x hx=>congrFun (reads p k x hx) i)
    have R := ((w k).smooth p i y hk).contDiffAt
      ((actual_spin_seed_target_open (U k) (Uo k) p).mem_nhds hk)
    exact (R.congr_of_eventuallyEq J).contDiffWithinAt
  · intro p y hy
    obtain ⟨k,hk⟩ := choice p y hy
    rw [reads p k y hk]
    exact (w k).unit p y hk
  · intro p y hy i
    obtain ⟨k,hk⟩ := choice p y hy
    have N : ∀ᶠ x in 𝓝 y,x∈actualSpinSeedTarget (U k) p :=
      (actual_spin_seed_target_open (U k) (Uo k) p).mem_nhds hk
    have J (a : Fin 2) : (fun x=>f p x a)=ᶠ[𝓝 y](fun x=>(w k).spinor p x a) :=
      N.mono (fun x hx=>congrFun (reads p k x hx) a)
    have E : actualNativeSpinPartial i (f p) y=actualNativeSpinPartial i ((w k).spinor p) y := by
      funext a
      exact congrArg (fun L : SpaceModel→L[ℝ]ℂ=>L (endUnitAxis i)) (J a).fderiv_eq
    unfold actualNativeSpinCov
    rw [E,reads p k y hk]
    exact (w k).par p y hk i
  · intro p q x hx hp hq
    let k := n x
    have kx : x∈U k := use x hx
    have Pp := actual_physical_spin_seed_chart_read (U k) p x kx hp
    have Qq := actual_physical_spin_seed_chart_read (U k) q x kx hq
    rw [reads q k _ Qq,reads p k _ Pp]
    exact (w k).transition p q x kx hp hq

theorem actual_developing_same_book_from_local_exhaustion
    (A : ActualFixedPhysicalSpinFrames (M:=M)) (D : Set M) (OD : IsOpen D)
    [LocallyPathConnectedSpace D] [SimplyConnectedSpace D]
    (U : ℕ→Set M) (Uo : ∀ n,IsOpen (U n))
    (Uc : ∀ n,PreconnectedSpace (U n))
    (directions : Monotone U) (UD : ∀ n,U n⊆D) (cover : D⊆⋃ n,U n)
    (b : D) (base : ∀ n,b.val∈U n)
    (z : ∀ n,ActualFixedParallelSeed A (U n)) :
    ∃ B : ActualParallelPhysicalSpinBook D, B.metric=A.metric ∧
      ∃ f : Ix3→M→ℝ,∀ x∈D,∀ a,HasMFDerivAt CutModel RModel (f a) x (B.coframe a x) := by
  obtain ⟨Z⟩ := actual_fixed_spin_global_from_nested_connected A D U Uo Uc directions UD cover b.val base z
  exact ⟨Z.toBook,rfl,Z.toBook.coframe_primitive OD b⟩

#print axioms actual_fixed_spin_global_from_nested_connected
#print axioms actual_developing_same_book_from_local_exhaustion
end
end EMClassification.Tod3.Recovery
