import integration_tod3.RecoveryActualFixedSpinSeeds
import integration_tod3.RecoveryActualParallelSpinUniqueness

/-! Actual connected-domain uniqueness for two physical parallel
sections in one fixed spin bundle. Equality is tested in any true
chart and propagates from precisely one shared base value. -/
namespace EMClassification.Tod3.Recovery
open Set Filter SpinClifford PairedGeometry
open scoped Manifold Topology ContDiff
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M]
  [IsManifold CutModel 1 M]

omit [IsManifold CutModel 1 M] in
theorem actual_fixed_seed_same_value_all_readers
    {A : ActualFixedPhysicalSpinFrames (M:=M)} {D E : Set M}
    (Z : ActualFixedParallelSeed A D) (W : ActualFixedParallelSeed A E)
    (p x : M) (hx : x∈D ∩ E) (hpx : x∈(extChartAt CutModel p).source) :
    Z.spinor p (extChartAt CutModel p x)=W.spinor p (extChartAt CutModel p x) ↔
      Z.spinor x (extChartAt CutModel x x)=W.spinor x (extChartAt CutModel x x) := by
  have C : x∈(extChartAt CutModel x).source := mem_extChartAt_source x
  let s := A.lift p x x
  have U : nativeSpinQNorm s=1 := A.liftUnit p x x hpx C
  rw [Z.transition p x x hx.1 hpx C,W.transition p x x hx.2 hpx C]
  constructor
  · exact congrArg (nativeSpinQAction s)
  · intro Eq
    have H := congrArg (nativeSpinQAction (nativeSpinQConj s)) Eq
    rw [(actual_c30r_spin_quaternion_inverse_action s U _).2,
      (actual_c30r_spin_quaternion_inverse_action s U _).2] at H
    exact H

omit [IsManifold CutModel 1 M] in
theorem actual_fixed_parallel_seeds_agree_on_connected_overlap
    {A : ActualFixedPhysicalSpinFrames (M:=M)} {D E U : Set M}
    [PreconnectedSpace U]
    (Z : ActualFixedParallelSeed A D) (W : ActualFixedParallelSeed A E)
    (O : IsOpen U) (UD : U⊆D) (UE : U⊆E) (b : U)
    (base : Z.spinor b.val (extChartAt CutModel b.val b.val)=
      W.spinor b.val (extChartAt CutModel b.val b.val)) :
    ∀ x∈U,∀ p,x∈(extChartAt CutModel p).source→
      Z.spinor p (extChartAt CutModel p x)=W.spinor p (extChartAt CutModel p x) := by
  let S : Set U := {u|Z.spinor u.val (extChartAt CutModel u.val u.val)=
    W.spinor u.val (extChartAt CutModel u.val u.val)}
  have openBoth (want : Bool) : IsOpen (if want then S else Sᶜ) := by
    rw [isOpen_iff_mem_nhds]
    intro x h
    let p := x.val
    let e := extChartAt CutModel p
    have xs : x.val∈e.source := mem_extChartAt_source x.val
    let K := actualSpinSeedTarget U p
    have Kopen : IsOpen K := actual_spin_seed_target_open U O p
    have hxK : e x.val∈K := actual_physical_spin_seed_chart_read U p x.val x.prop xs
    have kd : K⊆actualSpinSeedTarget D p := fun _ hy=>⟨hy.1,UD hy.2⟩
    have ke : K⊆actualSpinSeedTarget E p := fun _ hy=>⟨hy.1,UE hy.2⟩
    have cont : ContinuousAt (fun y : U=>e y.val) x :=
      ((continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds xs)).comp
        continuous_subtype_val.continuousAt
    have hs : ∀ᶠ y : U in 𝓝 x,y.val∈e.source :=
      continuous_subtype_val.continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds xs)
    have switch (y : U) (hy : y.val∈e.source) : y∈S ↔ Z.spinor p (e y.val)=W.spinor p (e y.val) :=
      (actual_fixed_seed_same_value_all_readers Z W p y.val ⟨UD y.prop,UE y.prop⟩ hy).symm
    cases want with
    | true =>
      have hE : Z.spinor p (e x.val)=W.spinor p (e x.val) :=
        (switch x xs).mp (by simpa only [Bool.true_eq,ite_true] using h)
      have LG := actual_native_parallel_spin_discrepancy_zero_germ K Kopen (A.metric p)
        (Z.spinor p) (W.spinor p)
        (fun j=>((Z.smooth p j).mono kd).differentiableOn (by simp))
        (fun j=>((W.smooth p j).mono ke).differentiableOn (by simp))
        (fun y hy=>Z.par p y (kd hy)) (fun y hy=>W.par p y (ke hy)) (e x.val) hxK hE
      filter_upwards [hs,LG.comp_tendsto cont] with y hy hy'
      simpa only [Bool.true_eq,ite_true] using (switch y hy).mpr hy'
    | false =>
      have nE : Z.spinor p (e x.val)≠W.spinor p (e x.val) := by
        intro r
        exact (show x∉S by simpa only [Bool.false_eq_true,ite_false,mem_compl_iff] using h)
          ((switch x xs).mpr r)
      obtain ⟨i,ni⟩ := not_forall.mp (show ¬∀ i,Z.spinor p (e x.val) i=W.spinor p (e x.val) i
        from fun q=>nE (funext q))
      let f : SpaceModel→ℂ := fun y=>Z.spinor p y i-W.spinor p y i
      have fc : ContinuousAt f (e x.val) :=
        (((Z.smooth p i).mono kd).continuousOn.continuousAt (Kopen.mem_nhds hxK)).sub
          (((W.smooth p i).mono ke).continuousOn.continuousAt (Kopen.mem_nhds hxK))
      have fc' : Tendsto f (𝓝 (e x.val)) (𝓝 (f (e x.val))) := fc
      have cont' : Tendsto (fun y : U=>e y.val) (𝓝 x) (𝓝 (e x.val)) := cont
      have CC : Tendsto (fun y : U=>f (e y.val)) (𝓝 x) (𝓝 (f (e x.val))) := fc'.comp cont'
      have G : ∀ᶠ y : U in 𝓝 x,f (e y.val)≠0 :=
        CC.eventually (isOpen_compl_singleton.mem_nhds (sub_ne_zero.mpr ni))
      filter_upwards [hs,G] with y hy hG
      change y∉S
      intro hp
      exact hG (sub_eq_zero.mpr (congrFun ((switch y hy).mp hp) i))
  have C : IsClopen S := ⟨by simpa using openBoth false,by simpa using openBoth true⟩
  have all : S=univ := C.eq_univ ⟨b,base⟩
  intro x hx p hp
  let y : U := ⟨x,hx⟩
  have hE : y∈S := all.symm ▸ trivial
  exact (actual_fixed_seed_same_value_all_readers Z W p x ⟨UD hx,UE hx⟩ hp).mpr hE

#print axioms actual_fixed_seed_same_value_all_readers
#print axioms actual_fixed_parallel_seeds_agree_on_connected_overlap
end
end EMClassification.Tod3.Recovery
