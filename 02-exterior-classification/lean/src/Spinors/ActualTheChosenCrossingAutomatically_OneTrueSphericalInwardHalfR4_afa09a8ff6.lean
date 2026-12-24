import integration_tod3.SpinActualTheRealCrossingChartRestrictsToTheSameInwardAnnulusAndKeepsBothOriginalMetricTransitionGerms
import integration_tod3.SpinActualTheSameTrueConnectedAnnulusDeterminesOneHandednessAndBothSeamCoframeTransitionRows

/-!
A chosen physical crossing owns one oriented Cholesky coframe of its
actual doubled Gram. The spin sign cover of its original inward
spherical half produces the ambient comparisons to every ordinary
original chart. No connectedness of particular intersections is
needed, and neither the Gram nor the chosen coordinate is replaced.
-/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Matrix Tod4 RestHarmonic SpinObstruction
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {M : Type*} [TopologicalSpace M]

structure ActualSpinOneFixedAmbientCollarReference
    (A : ActualSpatialMetricAtlas M) {U : Set M}
    (H : ActualSpinOrdinaryAmbientHalf A U) (o : M) (s : ℝ) where
  ref : M→M→NativeSpinQuaternion
  unit : ∀ p x,p∈U→x∈(A.chart o).source→x∈(A.chart p).source→nativeSpinQNorm (ref p x)=1
  compatible : ∀ p q x,p∈U→q∈U→x∈(A.chart o).source→
    x∈(A.chart p).source→x∈(A.chart q).source→
    nativeSpinQProduct (H.lift p q x) (ref p x)=ref q x
  physical : ∀ p x,p∈U→x∈(A.chart o).source→x∈(A.chart p).source→
    let y := A.chart o x
    let z := A.chart p x
    let C := actualPhysicalOrientedSpinCoframe s (A.metric o y)
    let Q := ref p x
    H.coframe p z*actualSpinAnnularDerivative (A.chart o) (A.chart p) y=nativeSpinQMatrix Q*C ∧
    C*actualSpinAnnularDerivative (A.chart p) (A.chart o) z=
      nativeSpinQMatrix (nativeSpinQConj Q)*H.coframe p z
  smooth : ∀ p∈U,
    (ContDiffOn ℝ ∞ (fun y=>(ref p ((A.chart o).symm y)).1) (A.spinOverlap o p) ∧
      ∀ i,ContDiffOn ℝ ∞ (fun y=>(ref p ((A.chart o).symm y)).2 i) (A.spinOverlap o p)) ∧
    (ContDiffOn ℝ ∞ (fun y=>(nativeSpinQConj (ref p ((A.chart p).symm y))).1) (A.spinOverlap p o) ∧
      ∀ i,ContDiffOn ℝ ∞ (fun y=>(nativeSpinQConj (ref p ((A.chart p).symm y))).2 i) (A.spinOverlap p o))

variable {A : ActualSpatialMetricAtlas M} {U : Set M} (Uo : IsOpen U) [Nonempty U]

theorem actual_spin_the_chosen_physical_crossing_and_its_one_inward_sphere_automatically_build_its_whole_ambient_spin_reference
    (F : ActualC30RMarkedSpinLift (A.restrictOpen U Uo))
    (H : ActualSpinOrdinaryAmbientHalf A U)
    (hP : ∀ p : U,H.coframe p.val=F.coframe p)
    (hQ : ∀ p q x : U,H.lift p.val q.val x.val=F.lift p q x)
    (inside : ∀ p∈U,(A.chart p).source⊆U)
    (sm : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (o : M) (s : ℝ) (s₂ : s*s=1)
    (sym : ∀ y∈(A.chart o).target,∀ i j,A.metric o y i j=A.metric o y j i)
    (pos : ∀ y∈(A.chart o).target,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric o y) v)
    {J : Set ℝ} (Jc : Convex ℝ J) :
    let C := A.restrictOpen U Uo
    let e := actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo A o
    (e.source≃ₜ J×ActualEndUnitSphere)→
    e.source→
    (∀ p x,x∈e.source→x∈(C.chart p).source→
      restMassActualDetOrientation (actualSpinAnnulusPhysicalFrameCovectors F.asPhysicalPrelift e p (e x)).det=s)→
    Nonempty (ActualSpinOneFixedAmbientCollarReference A H o s) := by
  classical
  intro C e band base signed
  have dom : e.target⊆(A.chart o).target := by
    intro y hy
    have R : y∈A.halfWrittenTarget U o := A.actualSpinInwardCrossing_target Uo o ▸ hy
    exact R.1
  have derivatives (p : U) :=
    A.actual_spin_the_true_inward_crossing_reads_both_ambient_chart_overlaps_and_all_smooth_coordinate_jets_at_their_own_angles Uo o p sm
  have gram (p x : U) (xe : x∈e.source) (xp : x∈(C.chart p).source) :
      A.metric o (e x)=actualNativeSpatialMetricPull (C.metric p) (actualSpinAnnularForward e (C.chart p)) (e x) := by
    have xo : x.val∈(A.chart o).source := by
      change x∈(actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo A o).source at xe
      rw [A.actualSpinInwardCrossing_source Uo o] at xe
      exact xe
    have xr : x.val∈(A.chart p.val).source := A.restrictOpenChart_mem_ambient U Uo p x xp
    have df := (A.actual_spin_the_two_transition_germs_of_the_same_inward_crossing_and_native_half_chart_are_exactly_their_original_ambient_germs Uo o p).1 _ (e.map_source xe)
    unfold actualNativeSpatialMetricPull
    rw [df.fderiv_eq,df.eq_of_nhds,A.actualSpinInwardCrossing_point Uo o x]
    exact A.metricTransition o p.val x.val ⟨xo,xr⟩
  obtain ⟨_,_,B,bphys⟩ := actual_spin_one_given_physical_annular_Gram_and_its_true_sign_make_all_cutoff_smooth_seam_spin_transition_rows
    F e Jc band base (fun p=>(derivatives p).2.2.1) (fun p=>(derivatives p).2.2.2)
    (A.metric o) s s₂ (fun i j=>(A.metricSmooth o i j).mono dom)
    (fun y hy=>sym y (dom hy)) (fun y hy=>pos y (dom hy)) gram signed
  let Q (p x : M) : NativeSpinQuaternion :=
    if hp : p∈U then B.Q ⟨p,hp⟩ (A.chart o x) else actualSpinQOne
  have q (p : U) (x : M) : Q p.val x=B.Q p (A.chart o x) := dite_eq_left p.property
  have ps (p x : U) (xp : x.val∈(A.chart p.val).source) : x∈(C.chart p).source := by
    change x∈(A.restrictOpenChart U Uo p).source
    rw [A.restrictOpenChart_source U Uo p]
    exact xp
  have es (x : U) (xo : x.val∈(A.chart o).source) : x∈e.source := by
    change x∈(actualSpinTheInwardRestrictionOfTheChosenCrossingChart Uo A o).source
    rw [A.actualSpinInwardCrossing_source Uo o]
    exact xo
  refine ⟨{ ref := Q, unit := ?_, compatible := ?_, physical := ?_, smooth := ?_ }⟩
  · intro p x h xo xp
    let a : U := ⟨p,h⟩
    let b : U := ⟨x,inside p h xp⟩
    change nativeSpinQNorm (Q a.val b.val)=1
    rw [q a b.val,←A.actualSpinInwardCrossing_point Uo o b]
    exact B.norm a b (es b xo) (ps a b xp)
  · intro p r x hp hr xo xp xr
    let a : U := ⟨p,hp⟩
    let b : U := ⟨r,hr⟩
    let u : U := ⟨x,inside p hp xp⟩
    change nativeSpinQProduct (H.lift a.val b.val u.val) (Q a.val u.val)=Q b.val u.val
    rw [hQ a b u,q a u.val,q b u.val,←A.actualSpinInwardCrossing_point Uo o u]
    exact B.compatible a b u (es u xo) (ps a u xp) (ps b u xr)
  · intro p x hp xo xp
    let a : U := ⟨p,hp⟩
    let u : U := ⟨x,inside p hp xp⟩
    have E := A.actualSpinInwardCrossing_point Uo o u
    let xa := (C.chart a) u
    have C₀ : xa=A.chart a.val u.val := A.restrictOpenChart_apply U Uo a u
    obtain ⟨df,di⟩ := A.actual_spin_the_two_transition_germs_of_the_same_inward_crossing_and_native_half_chart_are_exactly_their_original_ambient_germs Uo o a
    have d := (df _ (e.map_source (es u xo))).fderiv_eq (𝕜:=ℝ)
    have i := (di _ ((C.chart a).map_source (ps a u xp))).fderiv_eq (𝕜:=ℝ)
    have P₀ := bphys a u (es u xo) (ps a u xp)
    dsimp only [actualSpinAnnularDerivative] at P₀ ⊢
    rw [d,i,E] at P₀
    let xo' := A.chart o u.val
    let Q₀ := B.Q a xo'
    let K₀ := actualPhysicalOrientedSpinCoframe s (A.metric o xo')
    change F.coframe a xa*actualSpatialTransferMatrix (fderiv ℝ (A.transition o a.val) xo')=
      nativeSpinQMatrix Q₀*K₀ ∧
      K₀*actualSpatialTransferMatrix (fderiv ℝ (A.transition a.val o) xa)=
        nativeSpinQMatrix (nativeSpinQConj Q₀)*F.coframe a xa at P₀
    rw [C₀] at P₀
    let K := actualPhysicalOrientedSpinCoframe s (A.metric o (A.chart o u.val))
    let D := actualSpatialTransferMatrix (fderiv ℝ (A.transition o a.val) (A.chart o u.val))
    let L₁ := actualSpatialTransferMatrix (fderiv ℝ (A.transition a.val o) (A.chart a.val u.val))
    change H.coframe a.val (A.chart a.val u.val)*D=nativeSpinQMatrix (Q a.val u.val)*K ∧
      K*L₁=nativeSpinQMatrix (nativeSpinQConj (Q a.val u.val))*H.coframe a.val (A.chart a.val u.val)
    rw [hP a,q a u.val]
    exact P₀
  · intro p hp
    let a : U := ⟨p,hp⟩
    let V := A.spinOverlap o p
    let W := A.spinOverlap p o
    have ff : (actualSpinAnnularChartOverlap e (C.chart a) : Set SpaceModel)=V :=
      A.actual_spin_the_chosen_crossing_and_a_wholly_inward_ordinary_chart_keep_the_full_forward_ambient_overlap Uo o a (inside p hp)
    have read (y : SpaceModel) (hy : y∈(V : Set SpaceModel)) :
        Q p ((A.chart o).symm y)=B.Q a y := by
      rw [q a ((A.chart o).symm y),(A.chart o).right_inv hy.1]
    have a₀ := B.scalar a
    have aᵢ := B.vec a
    change ContDiffOn ℝ ∞ (fun y=>(B.Q a y).1) (actualSpinAnnularChartOverlap e (C.chart a) : Set SpaceModel) at a₀
    change ∀ j,ContDiffOn ℝ ∞ (fun y=>(B.Q a y).2 j) (actualSpinAnnularChartOverlap e (C.chart a) : Set SpaceModel) at aᵢ
    rw [ff] at a₀ aᵢ
    have into : MapsTo (A.transition p o) (W : Set SpaceModel) (V : Set SpaceModel) := by
      intro y hy
      let x := (A.chart p).symm y
      have ox : x∈(A.chart o).source := hy.2
      refine ⟨(A.chart o).map_source ox,?_⟩
      change (A.chart o).symm (A.chart o x)∈(A.chart p).source
      rw [(A.chart o).left_inv ox]
      exact (A.chart p).map_target hy.1
    refine ⟨⟨a₀.congr (fun y hy=>congrArg Prod.fst (read y hy)),
      fun j=>(aᵢ j).congr (fun y hy=>congrArg (fun z : NativeSpinQuaternion=>z.2 j) (read y hy))⟩,?_⟩
    have back (y : SpaceModel) : Q p ((A.chart p).symm y)=B.Q a (A.transition p o y) :=
      q a ((A.chart p).symm y)
    refine ⟨(a₀.comp (sm p o) into).congr (fun y _=>?_),
      fun j=>((aᵢ j).comp (sm p o) into).neg.congr (fun y _=>?_)⟩
    · change (nativeSpinQConj (Q p ((A.chart p).symm y))).1=(B.Q a (A.transition p o y)).1
      simp only [back y,nativeSpinQConj,Pi.neg_apply]
    · change (nativeSpinQConj (Q p ((A.chart p).symm y))).2 j= -(B.Q a (A.transition p o y)).2 j
      simp only [back y,nativeSpinQConj,Pi.neg_apply]

#print axioms actual_spin_the_chosen_physical_crossing_and_its_one_inward_sphere_automatically_build_its_whole_ambient_spin_reference
end
end EMClassification.Tod3.SpinClifford
