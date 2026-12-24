import C30RSeatSpin.OriginalPhysicalTheSameLocalBoundarySpinCocycleErasesTheNativeSingularObstructionOnItsOwnActualCompactCutBoundaryR2
import C30RSeatSpin.OriginalPhysicalSmallSingularChainsSplitIntoTheirTrueSubspaces
import integration_tod3.SpinActualTheRestrictedSpinLiftSuppliesItsExactOrdinaryAmbientDoubleChartRows

/-! The obstruction is still the ambient physical atlas's actual native
cocycle. Original open-half lifts are used only on the restriction of
each chart to that half. A chart centered on the half is therefore
permitted to cross the seam; no prescription outside the half enters
the local spin comparisons. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry RestHarmonic SpinObstruction SpinEnd
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

universe u
variable {X : Type u} [TopologicalSpace X]
variable {A : ActualSpatialMetricAtlas X} {o : RestActualSpatialClosedOrientedTwo A}

theorem the_actual_open_half_restriction_spin_annuls_the_same_ambient_double_obstruction_even_when_an_original_chart_crosses_the_seam
    (U : Set X) (uo : IsOpen U) [Nonempty U]
    (F : ActualC30RMarkedSpinLift (A.restrictOpen U uo))
    (mark : ∀p : U,∀y∈((A.restrictOpen U uo).chart p).target,
      F.coframe p y=actualPhysicalOrientedSpinCoframe (o.sign p.val y) (A.metric p.val y))
    (S : ActualOriginalPhysicalSingularSpinChoices A o)
    (unit : ∀p y,y∈(A.chart p).target→ o.sign p y*o.sign p y=1)
    (sym : ∀p y,y∈(A.chart p).target→∀ i j,A.metric p y i j=A.metric p y j i)
    (pos : ∀p y,y∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (diff : ∀p q,ContDiffOn ℝ ∞ (A.transition p q)
      ((A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source))
    (z : NativeChain X 2) (inside : z∈originalChainIn U 2) (closed : nativeDel2 X z=0) :
    S.originalSingularSpinObstruction z=0 := by
  let f : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let B := A.restrictOpen U uo
  let O (p : U) : Set U := f ⁻¹' (A.chart p.val).source
  let R (p : U) (q : X) (x : U) := A.signedSpinRotation o p.val q (A.chart p.val (f x))
  let Q (p q x : U) := F.lift q p x
  have sr (p x : U) (h : x∈O p) : x∈(B.chart p).source := by
    change x∈(A.restrictOpenChart U uo p).source
    rw [A.restrictOpenChart_source U uo p]
    exact h
  have rs (p x : U) (h : x∈(B.chart p).source) : x∈O p := by
    change x∈(A.restrictOpenChart U uo p).source at h
    rw [A.restrictOpenChart_source U uo p] at h
    exact h
  have cr (p x : U) : B.chart p x=A.chart p.val x.val :=
    A.restrictOpenChart_apply U uo p x
  have rows (p q x : U) (hp : x∈O p) (hq : x∈O q) :
      nativeSpinQMatrix (F.lift p q x)=R p q.val x := by
    have xp : x.val∈(A.chart p.val).source := hp
    have sp := (A.chart p.val).map_source xp
    have tp := (B.chart p).map_source (sr p x hp)
    have tq := (B.chart q).map_source (sr q x hq)
    let y := A.chart p.val x.val
    let T := actualPhysicalOrientedSpinCoframe (o.sign p.val y) (A.metric p.val y)
    let E := actualPhysicalOrientedSpinFrame (o.sign p.val y) (A.metric p.val y)
    have inv : T*E=1 := (actual_same_metric_oriented_frame_pair (o.sign p.val y)
      (unit _ _ sp) (A.metric p.val y) (sym _ _ sp) (pos _ _ sp)).1
    have row := F.physical p q x (sr p x hp) (sr q x hq)
    rw [mark q _ tq,mark p _ tp] at row
    have germ : B.transition p q=ᶠ[𝓝 (B.chart p x)] A.transition p.val q.val :=
      A.restrictOpen_transition_germ U uo p q _ tp
    rw [germ.fderiv_eq,cr p x,cr q x] at row
    change actualPhysicalOrientedSpinCoframe (o.sign q.val (A.chart q.val x.val))
      (A.metric q.val (A.chart q.val x.val))*actualSpatialJacobian (A.transition p.val q.val) y=
      nativeSpinQMatrix (F.lift p q x)*T at row
    have rm : R p q.val x =
        actualPhysicalOrientedSpinCoframe (o.sign q.val (A.chart q.val x.val))
          (A.metric q.val (A.chart q.val x.val))*actualSpatialJacobian (A.transition p.val q.val) y*E := by
      unfold R ActualSpatialMetricAtlas.signedSpinRotation
      dsimp only [f,ContinuousMap.coe_mk,y,E]
      have tr : A.transition p.val q.val (A.chart p.val x.val)=A.chart q.val x.val :=
        A.transition_reads xp
      rw [tr]
    rw [rm,row,Matrix.mul_assoc,inv,Matrix.mul_one]
  have cq (i j : U) : ContinuousOn (Q i j) (O i∩O j) := by
    let k (x : U) := B.chart j x
    have kc : ContinuousOn k (O i∩O j) :=
      (B.chart j).continuousOn.mono (fun x hx=>sr j x hx.2)
    have map : MapsTo k (O i∩O j) (B.spinOverlap j i) := by
      intro x hx
      refine ⟨(B.chart j).map_source (sr j x hx.2),?_⟩
      change (B.chart j).symm (B.chart j x)∈(B.chart i).source
      rw [(B.chart j).left_inv (sr j x hx.2)]
      exact sr i x hx.1
    have read (x : U) (hx : x∈O i∩O j) :
        (B.chart j).symm (k x)=x := (B.chart j).left_inv (sr j x hx.2)
    have a : ContinuousOn (fun x=>(Q i j x).1) (O i∩O j) := by
      apply (((F.smoothScalar j i).continuousOn.comp kc map)).congr
      intro x hx
      change (F.lift j i x).1=(F.lift j i ((B.chart j).symm (k x))).1
      rw [read x hx]
    have b : ContinuousOn (fun x=>(Q i j x).2) (O i∩O j) := by
      apply continuousOn_pi.mpr
      intro l
      apply (((F.smoothVector j i l).continuousOn.comp kc map)).congr
      intro x hx
      change (F.lift j i x).2 l=(F.lift j i ((B.chart j).symm (k x))).2 l
      rw [read x hx]
    exact a.prodMk b
  let W : ActualOriginalLocalBoundarySpinFrames A o f U := {
    U:=O
    open_U:=fun i=>(A.chart i.val).open_source.preimage f.continuous
    cover:=fun x=>⟨x,A.memSource x.val⟩
    mat:=R
    cont:=fun i p=>(A.signed_spin_rotation_continuous_on_its_actual_pair_of_spatial_chart_sources
      o unit sym pos diff i.val p).comp f.continuous.continuousOn (fun _ h=>h)
    ortho:=fun _ _ _ h hp=>(A.signed_spin_rotation_is_actual_unit_and_reverse_on_the_same_physical_overlap
      o unit sym pos h hp).1
    det:=fun _ _ _ h hp=>(A.signed_spin_rotation_is_actual_unit_and_reverse_on_the_same_physical_overlap
      o unit sym pos h hp).2.1
    chart:=fun _ _ _ _ h hp hq=>
      (A.signed_spin_rotation_has_actual_three_chart_composition o unit sym pos h hp hq).symm
    spin:=Q
    spin_cont:=cq
    spin_norm:=fun i j x hi hj=>F.unit j i x (sr j x hj) (sr i x hi)
    comparison:=by
      intro i j p x hi hj hp
      change R j p x=R i p x*nativeSpinQMatrix (F.lift j i x)
      rw [rows j i x hj hi]
      exact (A.signed_spin_rotation_has_actual_three_chart_composition o unit sym pos hj hi hp).symm
    spin_cocycle:=fun i j k x hi hj hk=>
      F.cocycle k j i x (sr k x hk) (sr j x hj) (sr i x hi) }
  obtain ⟨c,cz⟩ := inside
  have d : nativeDel2 U c=0 := by
    apply nativeChainPush_injective f Subtype.val_injective 1
    rw [map_zero,←nativeDel2_push]
    change nativeDel2 X (nativeSubspacePush U 2 c)=0
    rw [cz,closed]
  have kill := W.the_actual_local_boundary_spin_frames_kill_the_same_native_singular_obstruction_on_every_original_boundary_two_cycle
    S unit sym pos diff c d
  change S.originalSingularSpinObstruction (nativeSubspacePush U 2 c)=0 at kill
  simpa only [cz] using kill

#print axioms the_actual_open_half_restriction_spin_annuls_the_same_ambient_double_obstruction_even_when_an_original_chart_crosses_the_seam
end
end EMClassification.Tod3.SpinClifford

