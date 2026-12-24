import TOD6_OTHER_END_ACTUAL_TWO_SIGNED_ROOTS_NATIVE_PROJECTION_ROOM_R3
import TOD6_OTHER_END_ACTUAL_TWO_ROOT_ROOM_SHRINKS_COMMON_HEIGHT
import TOD6_OTHER_END_ACTUAL_TWO_AXIS_ROOTS_TRUE_BOUNDARY_SIGNS
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_CORNER_MAXIMUM_OF_TWO_ROOTS_HAS_ONE_CONNECTED_EXTERIOR_ROOM_AND_EVERY_EDGE_POINT_IS_APPROACHED_R2

namespace EMClassification.Tod4
open Set Filter Function Metric Topology
open scoped Topology ContDiff Manifold
noncomputable section

private theorem actualS1_contDiffAt_one_on_neighborhood
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {h : Y→Z} {x : Y} (H : ContDiffAt ℝ ∞ h x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 h y := by
  have H₁ : ContDiffAt ℝ 1 h x := H.of_le (by simp)
  exact H₁.eventually (by simp)

private theorem actualS1_implicit_collar_keeps_the_entire_true_zero_germ
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (d : Y×ℝ→ℝ) (p : Y) (h : d (p,0)=0)
    (s : ContDiffAt ℝ ∞ d (p,0)) (vert : fderiv ℝ d (p,0) (0,1)≠0) :
    ∃ b : Y→ℝ,b p=0 ∧ ContDiffAt ℝ ∞ b p ∧
      ∀ᶠ w : Y×ℝ in 𝓝 (p,0),d w=0 ↔ w.2=b w.1 := by
  let c := fderiv ℝ d (p,0) (0,1)
  have c0 : c≠0 := vert
  let L : ℝ→L[ℝ]ℝ := c • ContinuousLinearMap.id ℝ ℝ
  let J : ℝ→L[ℝ]ℝ := c⁻¹ • ContinuousLinearMap.id ℝ ℝ
  let I : ℝ≃L[ℝ]ℝ := ContinuousLinearEquiv.equivOfInverse L J
    (fun x=>by change c⁻¹*(c*x)=x;field_simp)
    (fun x=>by change c*(c⁻¹*x)=x;field_simp)
  have E : (fderiv ℝ d (p,0)).comp (ContinuousLinearMap.inr ℝ Y ℝ)=L := by
    apply ContinuousLinearMap.ext
    intro x
    change fderiv ℝ d (p,0) (0,x)=c*x
    rw [show ((0,x):Y×ℝ)=x • ((0,1):Y×ℝ) by simp,map_smul,smul_eq_mul,mul_comm x c]
  have Q : ((fderiv ℝ d (p,0)).comp (ContinuousLinearMap.inr ℝ Y ℝ)).IsInvertible := by
    rw [E]; exact ⟨I,rfl⟩
  let b := s.implicitFunction (by decide) Q
  have fit : ∀ᶠ w in 𝓝 (p,0),d w=d (p,0)↔b w.1=w.2 :=
    s.eventually_apply_eq_iff_implicitFunction _ _
  exact ⟨b,(fit.self_of_nhds).mp rfl,s.contDiffAt_implicitFunction _ _,
    fit.mono (fun x X=>by rw [h] at X; exact X.trans eq_comm)⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel ∞ M]

/-- A genuine relatively open finite piece of one smooth physical section:
the same written coordinate reads the open cut and the finite edge.
Both faces may be active, or one actual constraint may be used twice. -/
structure ActualS1FiniteHalfRoom (p : M) (K side : Set M) where
  U : Set M
  open_U : IsOpen U
  center : p ∈ U
  r : ℝ
  τ : ℝ
  r_pos : 0<r
  τ_pos : 0<τ
  a : LabelPlane→ℝ
  b : LabelPlane→ℝ
  roots_zero : a 0=0 ∧ b 0=0
  roots_smooth : ContDiffAt ℝ ∞ a 0 ∧ ContDiffAt ℝ ∞ b 0
  roots_continuous : ContinuousOn a (ball 0 r) ∧ ContinuousOn b (ball 0 r)
  write : LabelPlane×ℝ→M
  read : M→LabelPlane×ℝ
  write_center : write (0,0)=p
  continuous_write : ContinuousOn write (ball 0 r ×ˢ Ioo (-τ) τ)
  continuous_read : ContinuousOn read U
  map_write : MapsTo write (ball 0 r ×ˢ Ioo (-τ) τ) (U∩K)
  left_read : ∀ w∈ball 0 r ×ˢ Ioo (-τ) τ, read (write w)=w
  exact_open : (U∩K)∩side =
    write '' {w | w.1∈ball 0 r ∧ max (a w.1) (b w.1)<w.2 ∧ w.2<τ}
  exact_edge : (U∩closure (K∩side))\side =
    (fun y=>write (y,max (a y) (b y))) '' ball 0 r
  connected_open : IsPreconnected ((U∩K)∩side)
  connected_edge : IsPreconnected ((U∩closure (K∩side))\side)

set_option maxHeartbeats 18000000 in
/-- In the original physical chart let the tangent of the smooth finite
section strictly increase both of its actual signed constraints. The
vertical defining derivative regraphs precisely that section, and its
tangent differentiates to the *same* physical vector in the new graph.
The implicit roots and connected open and closed-side traces therefore
belong to the same side, even when the original ambient exterior has
another local component at the same physical point. -/
theorem actualS1_actual_tangent_for_both_true_signs_owns_the_whole_connected_half_room
    (p : M) (K side : Set M) (θ f g : SpaceTimeModel→ℝ)
    (L : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel)
    (v : SpaceTimeModel)
    (Good : Set M) (good : Good ∈ 𝓝 p) :
    let e := extChartAt STModel p
    let z := e p
    θ z=0→f z=0→g z=0→ContDiffAt ℝ ∞ θ z→ContDiffAt ℝ ∞ f z→ContDiffAt ℝ ∞ g z→
    (∀ᶠ w in 𝓝 z, θ w=0↔e.symm w∈K)→
    (∀ᶠ q in 𝓝 p,q∈side↔0<f (e q)∧0<g (e q))→
    fderiv ℝ θ z (L (1,0))≠0→fderiv ℝ θ z v=0→
    0<fderiv ℝ f z v→0<fderiv ℝ g z v→
    ∃ P : ActualS1FiniteHalfRoom p K side,P.U⊆Good := by
  intro e z zθ zf zg Sθ Sf Sg real sign vert tan plus minus
  let J : (SpaceModel×ℝ)→L[ℝ]SpaceTimeModel := L.toContinuousLinearMap.comp
    ((ContinuousLinearMap.snd ℝ SpaceModel ℝ).prod (ContinuousLinearMap.fst ℝ SpaceModel ℝ))
  have jv (x : SpaceModel×ℝ) : J x=L (x.2,x.1) := rfl
  let d := fun w : SpaceModel×ℝ=>z+J w
  let Θ := θ ∘ d
  let w₀ : SpaceModel×ℝ := (0,0)
  have d0 : d w₀=z := by
    change z+J (0:SpaceModel×ℝ)=z
    rw [map_zero,add_zero]
  have dS : ContDiff ℝ ∞ d := contDiff_const.add J.contDiff
  have dJ (w : SpaceModel×ℝ) : HasFDerivAt d J w := J.hasFDerivAt.const_add _
  have Cθ : ContDiffAt ℝ ∞ θ (d w₀) := d0.symm ▸ Sθ
  have Tθ : ContDiffAt ℝ ∞ Θ w₀ := Cθ.comp _ dS.contDiffAt
  have Θ0 : Θ w₀=0 := by change θ (d w₀)=0; rw [d0,zθ]
  have jetΘ : HasFDerivAt Θ ((fderiv ℝ θ z).comp J) w₀ := by
    simpa only [d0] using (Cθ.differentiableAt (by simp)).hasFDerivAt.comp w₀ (dJ w₀)
  have Vθ : fderiv ℝ Θ w₀ (0,1)≠0 := by
    rw [jetΘ.fderiv,ContinuousLinearMap.comp_apply,jv]
    exact vert
  obtain ⟨h,h0,hS,hGraph⟩ := actualS1_implicit_collar_keeps_the_entire_true_zero_germ Θ 0 Θ0 Tθ Vθ
  let hWrite := fun x : SpaceModel=>(x,h x)
  let H := d ∘ hWrite
  have H0 : H 0=z := by change d (0,h 0)=z; rw [h0]; exact d0
  have wS : ContDiffAt ℝ ∞ hWrite 0 := contDiff_id.contDiffAt.prodMk hS
  have HS : ContDiffAt ℝ ∞ H 0 := (show ContDiffAt ℝ ∞ d (hWrite 0) from dS.contDiffAt).comp 0 wS
  have wJ : HasFDerivAt hWrite
      ((ContinuousLinearMap.id ℝ SpaceModel).prod (fderiv ℝ h 0)) 0 :=
    (hasFDerivAt_id (𝕜:=ℝ) (0:SpaceModel)).prodMk (hS.differentiableAt (by simp)).hasFDerivAt
  have HJ : HasFDerivAt H
      (J.comp ((ContinuousLinearMap.id ℝ SpaceModel).prod (fderiv ℝ h 0))) 0 :=
    (dJ (hWrite 0)).comp 0 wJ
  have Hθ : θ ∘ H =ᶠ[𝓝 (0:SpaceModel)] (fun _=>0) := by
    have T : Tendsto (fun x : SpaceModel=>(x,h x)) (𝓝 0) (𝓝 (0,(0:ℝ))) := by
      rw [←h0]
      exact (continuousAt_id.prodMk hS.continuousAt).tendsto
    exact (T.eventually hGraph).mono (fun x X=>X.mpr rfl)
  have Zθ : HasFDerivAt (θ ∘ H) (0 : SpaceModel→L[ℝ]ℝ) 0 :=
    (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) (0:SpaceModel)).congr_of_eventuallyEq Hθ
  let u := (L.symm v).2
  let t := (L.symm v).1
  have t0 : v=L (t,u) := (L.apply_symm_apply _).symm
  have tJet : fderiv ℝ h 0 u=t := by
    have jθ : HasFDerivAt θ (fderiv ℝ θ z) (H 0) := H0.symm ▸ (Sθ.differentiableAt (by simp)).hasFDerivAt
    have der : fderiv ℝ θ z (L (fderiv ℝ h 0 u,u))=0 := by
      have W := congrArg (fun A : SpaceModel→L[ℝ]ℝ=>A u) ((jθ.comp 0 HJ).unique Zθ)
      exact W
    have diff : L (fderiv ℝ h 0 u,u)-L (t,u)=(fderiv ℝ h 0 u-t) • L (1,0) := by
      rw [←map_sub,←map_smul]
      congr 1
      ext <;> simp
    have dt : fderiv ℝ θ z ((fderiv ℝ h 0 u-t) • L (1,0))=0 := by
      rw [←diff,map_sub,der,←t0,tan,sub_zero]
    rw [map_smul,smul_eq_mul] at dt
    exact sub_eq_zero.mp ((mul_eq_zero.mp dt).resolve_right vert)
  have hv : fderiv ℝ H 0 u=v := by
    rw [HJ.fderiv,ContinuousLinearMap.comp_apply]
    change L (fderiv ℝ h 0 u,u)=v
    rw [tJet,←t0]
  have uNZ : u≠0 := by
    intro n
    have vz : v=0 := by rw [←hv,n,map_zero]
    rw [vz,map_zero] at plus
    exact (lt_irrefl _) plus
  let A := f ∘ H
  let B := g ∘ H
  have a0 : A 0=0 := by change f (H 0)=0; rw [H0,zf]
  have b0 : B 0=0 := by change g (H 0)=0; rw [H0,zg]
  have pull (k : SpaceTimeModel→ℝ) (S : ContDiffAt ℝ ∞ k z) :
      ContDiffAt ℝ ∞ (k ∘ H) 0 ∧ fderiv ℝ (k ∘ H) 0 u=fderiv ℝ k z v := by
    have C : ContDiffAt ℝ ∞ k (H 0) := H0.symm ▸ S
    refine ⟨C.comp 0 HS,?_⟩
    have D := (C.differentiableAt (by simp)).hasFDerivAt.comp 0
      (HS.differentiableAt (by simp)).hasFDerivAt
    rw [D.fderiv,ContinuousLinearMap.comp_apply,hv,H0]
  have AS := (pull f Sf).1
  have BS := (pull g Sg).1
  have aP := (pull f Sf).2.symm ▸ plus
  have bP := (pull g Sg).2.symm ▸ minus
  obtain ⟨_,E,_,_,_,_,axis⟩ := other_end_actual_fixed_projection_has_native_cartesian_product u uNZ
  let D : Set SpaceModel := {x | 0<A x∧0<B x}
  obtain ⟨a,b,a₀,b₀,aS,bS,_,_,r,hr,s,hs,roots⟩ :=
    other_end_actual_two_signed_constraints_same_projection_and_exact_center_slopes
      D A B 0 u E axis a0 b0 AS BS
      ((actualS1_contDiffAt_one_on_neighborhood AS).mono (fun _ S=>S.differentiableAt (by simp)))
      ((actualS1_contDiffAt_one_on_neighborhood BS).mono (fun _ S=>S.differentiableAt (by simp)))
      aP bP (Filter.Eventually.of_forall (fun _=>Iff.rfl))
  have pe : p∈e.source := mem_extChartAt_source p
  have ze : z∈e.target := e.map_source pe
  have ep : e.symm z=p := e.left_inv pe
  have sE : Tendsto e.symm (𝓝 z) (𝓝 p) := ep ▸
    (((continuousOn_extChartAt_symm (I:=STModel) p).continuousAt
      ((isOpen_extChartAt_target (I:=STModel) p).mem_nhds ze)).tendsto)
  let toPair := fun w : SpaceTimeModel=>((L.symm (w-z)).2,(L.symm (w-z)).1)
  have pair0 : toPair z=w₀ := by simp [toPair,w₀]
  have pairC : Continuous toPair :=
    (L.symm.continuous.comp (continuous_id.sub continuous_const)).snd.prodMk
      (L.symm.continuous.comp (continuous_id.sub continuous_const)).fst
  have pairT : Tendsto toPair (𝓝 z) (𝓝 w₀) := pair0 ▸ pairC.continuousAt.tendsto
  have back (w : SpaceTimeModel) : d (toPair w)=w := by
    change z+J (toPair w)=w
    rw [jv]
    change z+L ((L.symm (w-z)).1,(L.symm (w-z)).2)=w
    rw [show ((L.symm (w-z)).1,(L.symm (w-z)).2)=L.symm (w-z) from Prod.ext rfl rfl,
      L.apply_symm_apply]
    abel
  have readH (x : SpaceModel) : toPair (H x)=(x,h x) := by
    have eq : toPair (d (x,h x))=(x,h x) := by
      change ((L.symm (z+J (x,h x)-z)).2,(L.symm (z+J (x,h x)-z)).1)=(x,h x)
      rw [add_comm z _,add_sub_cancel_right,jv,L.symm_apply_apply]
    exact eq
  have all : ∀ᶠ w in 𝓝 z,w∈e.target∧e.symm w∈Good∧
      (e.symm w∈K ↔ (toPair w).2=h (toPair w).1)∧
      (e.symm w∈side↔0<f w∧0<g w) ∧ ContinuousAt f w ∧ ContinuousAt g w := by
    filter_upwards [(isOpen_extChartAt_target (I:=STModel) p).mem_nhds ze,sE.eventually good,
      real,pairT.eventually hGraph,sE.eventually sign,
      (actualS1_contDiffAt_one_on_neighborhood Sf).mono (fun _ S=>S.continuousAt),
      (actualS1_contDiffAt_one_on_neighborhood Sg).mono (fun _ S=>S.continuousAt)]
      with w W G K Z S Cf Cg
    have c : Θ (toPair w)=θ w := by change θ (d (toPair w))=θ w;rw [back]
    have l : e (e.symm w)=w := e.right_inv W
    rw [c] at Z
    rw [l] at S
    exact ⟨W,G,K.symm.trans Z,S,Cf,Cg⟩
  obtain ⟨N,nAll,No,Nz⟩ := _root_.mem_nhds_iff.mp all
  let enter := H ∘ E
  have e0 : enter (0,0)=z := by
    change H (E (0,0))=z
    rw [←Prod.zero_eq_mk,map_zero,H0]
  have enterC : ContDiffAt ℝ ∞ enter (0,0) := by
    refine (show ContDiffAt ℝ ∞ H (E (0,0)) from ?_).comp _ E.contDiff.contDiffAt
    rw [←Prod.zero_eq_mk,map_zero]
    exact HS
  have eNear := enterC.continuousAt.tendsto.eventually (No.mem_nhds (e0.symm ▸ Nz))
  have aNear := (actualS1_contDiffAt_one_on_neighborhood aS).mono (fun _ S=>S.continuousAt)
  have bNear := (actualS1_contDiffAt_one_on_neighborhood bS).mono (fun _ S=>S.continuousAt)
  have eNearC : ∀ᶠ q in 𝓝 ((0:LabelPlane),(0:ℝ)), ContinuousAt enter q :=
    (actualS1_contDiffAt_one_on_neighborhood enterC).mono (fun _ S=>S.continuousAt)
  let N' : Set (LabelPlane×ℝ) := enter ⁻¹' N ∩ {q | ContinuousAt enter q} ∩
      Prod.fst ⁻¹' {y | ContinuousAt a y ∧ ContinuousAt b y}
  have n' : N'∈𝓝 ((0:LabelPlane),(0:ℝ)) := by
    exact (eNear.and eNearC).and
      ((continuous_fst.tendsto ((0:LabelPlane),(0:ℝ))).eventually (aNear.and bNear))
  let I : LabelPlane×ℝ→LabelPlane×ℝ := id
  obtain ⟨δ,hδ,τ,hτ,δr,τs,small,near⟩ :=
    other_end_actual_centered_two_root_room_shrinks_with_common_interior_height
      I N' continuousAt_id n' a b a₀ b₀ aS.continuousAt bS.continuousAt r s hr hs
  let V := ball (0:LabelPlane) δ
  let O := V×ˢ Ioo (-τ) τ
  let W : Set (LabelPlane×ℝ) := {q|q.1∈V∧max (a q.1) (b q.1)<q.2∧q.2<τ}
  let m := fun y=>max (a y) (b y)
  let uRead := fun w : SpaceTimeModel=>E.symm (toPair w).1
  let U := e.source ∩ e ⁻¹' (N∩uRead ⁻¹' O)
  let write := e.symm ∘ enter
  let read := uRead ∘ e
  have Oc : IsOpen O := isOpen_ball.prod isOpen_Ioo
  have uC : Continuous uRead := E.symm.continuous.comp pairC.fst
  have Uo : IsOpen U :=
    (continuousOn_extChartAt (I:=STModel) p).isOpen_inter_preimage
      (isOpen_extChartAt_source (I:=STModel) p) (No.inter (Oc.preimage uC))
  have o0 : ((0:LabelPlane),(0:ℝ))∈O :=
    ⟨mem_ball_self hδ,neg_lt_zero.mpr hτ,hτ⟩
  have pU : p∈U := by
    refine ⟨pe,Nz,?_⟩
    change uRead z∈O
    simpa only [uRead,pair0,w₀,Prod.fst_zero,map_zero,Prod.zero_eq_mk] using o0
  have UG : U⊆Good := fun q Q=>by simpa only [e.left_inv Q.1] using (nAll Q.2.1).2.1
  have Oread (q : LabelPlane×ℝ) (Q : q∈O) :
      enter q∈N ∧ ContinuousAt enter q ∧ ContinuousAt a q.1 ∧ ContinuousAt b q.1 := by
    have R : (enter q∈N ∧ ContinuousAt enter q) ∧ (ContinuousAt a q.1 ∧ ContinuousAt b q.1) := near Q
    exact ⟨R.1.1,R.1.2,R.2⟩
  have eRead (q : LabelPlane×ℝ) : uRead (enter q)=q := by
    change E.symm (toPair (H (E q))).1=q
    rw [readH,E.symm_apply_apply]
  have writeMap (q : LabelPlane×ℝ) (Q : q∈O) : write q∈U∩K := by
    have Nq := (Oread q Q).1
    have R := nAll Nq
    have chart : e (write q)=enter q := e.right_inv R.1
    refine ⟨⟨e.map_target R.1,?_⟩,?_⟩
    · change e (write q) ∈ N∩uRead ⁻¹' O
      rw [chart]
      exact ⟨Nq,by change uRead (enter q)∈O; rw [eRead]; exact Q⟩
    · apply R.2.2.1.mpr
      change (toPair (H (E q))).2=h (toPair (H (E q))).1
      rw [readH]
  have wC : ContinuousOn write O := by
    intro q Q
    have C := nAll (Oread q Q).1
    exact (((continuousOn_extChartAt_symm (I:=STModel) p).continuousAt
      ((isOpen_extChartAt_target (I:=STModel) p).mem_nhds C.1)).comp
      (Oread q Q).2.1).continuousWithinAt
  have rC : ContinuousOn read U := uC.comp_continuousOn
    ((continuousOn_extChartAt (I:=STModel) p).mono inter_subset_left)
  have wLeft (q : LabelPlane×ℝ) (Q : q∈O) : read (write q)=q := by
    change uRead (e (e.symm (enter q)))=q
    rw [e.right_inv (nAll (Oread q Q).1).1,eRead]
  have wRight (q : M) (Q : q∈U∩K) : write (read q)=q := by
    have V := nAll Q.1.2.1
    have S := V.2.2.1.mp (show e.symm (e q)∈K from (e.left_inv Q.1.1).symm ▸ Q.2)
    change e.symm (H (E (E.symm (toPair (e q)).1)))=q
    rw [E.apply_symm_apply]
    change e.symm (d ((toPair (e q)).1,h (toPair (e q)).1))=q
    rw [←S,show ((toPair (e q)).1,(toPair (e q)).2)=toPair (e q) from Prod.ext rfl rfl,
      back,e.left_inv Q.1.1]
  have aC : ContinuousOn a V := fun y Y=>(Oread (y,0) ⟨Y,o0.2⟩).2.2.1.continuousWithinAt
  have bC : ContinuousOn b V := fun y Y=>(Oread (y,0) ⟨Y,o0.2⟩).2.2.2.continuousWithinAt
  have lipI (y : LabelPlane) (Y : y∈V) : m y∈Ioo (-τ) τ := by
    have R := small y Y
    exact ⟨(by linarith only [R.1.1,hτ] : -τ<a y).trans_le (le_max_left _ _),
      max_lt (by linarith only [R.1.2,hτ]) (by linarith only [R.2.2,hτ])⟩
  have limI : Ioo (-τ) τ⊆Ioo (-s) s := fun _ Q=>
    ⟨(neg_le_neg τs).trans_lt Q.1,Q.2.trans_le τs⟩
  have signI (q : LabelPlane×ℝ) (Q : q∈O) :
      (write q∈side ↔ m q.1<q.2) ∧
      ((0≤f (enter q) ∧ 0≤g (enter q) ∧ (f (enter q)=0∨g (enter q)=0))↔q.2=m q.1) := by
    obtain ⟨SA,SB,AA,BB,_⟩ := roots q.1 (ball_subset_ball δr Q.1)
    have P := other_end_actual_two_active_axis_roots_read_whole_side
      (fun t=>A (0+E (q.1,t))) (fun t=>B (0+E (q.1,t))) (a q.1) (b q.1)
      (Ioo (-s) s) SA.1 SB.1 SA.2 SB.2 AA BB q.2 (limI Q.2)
    have C := nAll (Oread q Q).1
    have R := C.2.2.2.1
    exact ⟨R.trans (by simpa only [zero_add,A,B,Function.comp_apply,enter,m] using P.1),
      by simpa only [zero_add,A,B,Function.comp_apply,enter,m] using P.2⟩
  have WO : W⊆O := fun q Q=>⟨Q.1,(lipI _ Q.1).1.trans Q.2.1,Q.2.2⟩
  have exactW : (U∩K)∩side=write '' W := by
    refine subset_antisymm ?_ ?_
    · intro q Q
      have Lq : read q∈O := Q.1.1.2.2
      refine ⟨read q,⟨Lq.1,(signI _ Lq).1.mp ((wRight q Q.1).symm ▸ Q.2),Lq.2.2⟩,wRight q Q.1⟩
    · rintro _ ⟨q,Q,rfl⟩
      exact ⟨writeMap q (WO Q),(signI _ (WO Q)).1.mpr Q.2.1⟩
  have Wpre := actualS1_true_two_signed_roots_have_one_connected_exterior_room_and_the_same_maximum_edge
    V (convex_ball _ _).isPreconnected a b aC bC τ (fun y Y=>(lipI y Y).2)
  have edgeN : ∀ q∈U, q∈closure (K∩side)→q∈K ∧ 0≤f (e q) ∧ 0≤g (e q) := by
    intro q Q cl
    have S : e q∈N := Q.2.1
    have P := nAll S
    have Eq : e.symm (e q)=q := e.left_inv Q.1
    have ec := (continuousOn_extChartAt (I:=STModel) p).continuousAt
      ((isOpen_extChartAt_source (I:=STModel) p).mem_nhds Q.1)
    have qc := pairC.continuousAt.comp ec
    have aC' : ContinuousAt (fun x : M=>(toPair (e x)).1) q := qc.fst
    have bC' : ContinuousAt (fun x : M=>(toPair (e x)).2) q := qc.snd
    have RR : read q∈O := Q.2.2
    have HS' : ContinuousAt h (toPair (e q)).1 := by
      have c := (Oread (read q) RR).2.1
      -- The height continuity can be read either from true graph coordinates
      -- or from their preselected neighborhood. The latter is used below.
      have ev : ContinuousAt enter (read q) := c
      have rr : E (read q)=(toPair (e q)).1 := E.apply_symm_apply _
      have ev' : ContinuousAt enter (E.symm (E (read q))) := by
        rwa [E.symm_apply_apply]
      have hRead : ContinuousAt (fun y=> (toPair (enter (E.symm y))).2) (E (read q)) :=
        pairC.snd.continuousAt.comp (ev'.comp E.symm.continuous.continuousAt)
      have same : (fun y=>(toPair (enter (E.symm y))).2)=h := funext (fun y=>by
        change (toPair (H (E (E.symm y)))).2=h y
        rw [E.apply_symm_apply,readH])
      rw [same,rr] at hRead
      exact hRead
    have closedTest (v w : M→ℝ) (vc : ContinuousAt v q) (wc : ContinuousAt w q)
      (event : ∀ x∈U∩(K∩side),v x≤w x) : v q≤w q := by
      by_contra hn
      have bad : ∀ᶠ x in 𝓝 q,w x<v x :=
        ((vc.sub wc).tendsto.eventually (Ioi_mem_nhds (sub_pos.mpr (lt_of_not_ge hn)))).mono
          (fun _ X=>sub_pos.mp X)
      obtain ⟨x,X,L⟩ := mem_closure_iff_nhds.mp cl _ (inter_mem (Uo.mem_nhds Q) bad)
      exact not_lt_of_ge (event x ⟨X.1,L⟩) X.2
    have HC : ContinuousAt (fun x : M => h ((toPair (e x)).1)) q :=
      ContinuousAt.comp (f:=fun x : M => (toPair (e x)).1) HS' aC'
    have equal : (toPair (e q)).2=h (toPair (e q)).1 := by
      have ev (x : M) (X : x∈U∩(K∩side)) :
          (toPair (e x)).2=h (toPair (e x)).1 :=
        (nAll X.1.2.1).2.2.1.mp ((e.left_inv X.1.1).symm ▸ X.2.1)
      exact le_antisymm (closedTest _ _ bC' HC (fun x X=>(ev x X).le))
        (closedTest _ _ HC bC' (fun x X=>(ev x X).symm.le))
    have nonneg (k : SpaceTimeModel→ℝ) (kc : ContinuousAt k (e q))
      (test : ∀ x∈U∩(K∩side),0<k (e x)) : 0≤k (e q) :=
      closedTest (fun _=>0) (k∘e) continuousAt_const (kc.comp ec) (fun x X=>(test x X).le)
    refine ⟨Eq ▸ P.2.2.1.mpr equal,nonneg f P.2.2.2.2.1 ?_,nonneg g P.2.2.2.2.2 ?_⟩
    · intro x X
      exact ((nAll X.1.2.1).2.2.2.1.mp ((e.left_inv X.1.1).symm ▸ X.2.2)).1
    · intro x X
      exact ((nAll X.1.2.1).2.2.2.1.mp ((e.left_inv X.1.1).symm ▸ X.2.2)).2
  have exactE : (U∩closure (K∩side))\side = (fun y=>write (y,m y)) '' V := by
    refine subset_antisymm ?_ ?_
    · intro q Q
      obtain ⟨qK,F,G⟩ := edgeN q Q.1.1 Q.1.2
      have Rq : read q∈O := Q.1.1.2.2
      have backQ := wRight q ⟨Q.1.1,qK⟩
      have eq : e q = enter (read q) :=
        (congrArg e backQ).symm.trans (e.right_inv (nAll (Oread _ Rq).1).1)
      rw [eq] at F G
      have zero : f (enter (read q))=0∨g (enter (read q))=0 := by
        by_contra H
        have FF : f (enter (read q))≠0 := fun e=>H (Or.inl e)
        have GG : g (enter (read q))≠0 := fun e=>H (Or.inr e)
        have openS := (nAll (Oread _ Rq).1).2.2.2.1.mpr
          ⟨lt_of_le_of_ne F (Ne.symm FF),lt_of_le_of_ne G (Ne.symm GG)⟩
        exact Q.2 (backQ ▸ openS)
      have height := (signI _ Rq).2.mp ⟨F,G,zero⟩
      refine ⟨(read q).1,Rq.1,?_⟩
      change write ((read q).1,m (read q).1)=q
      rw [←height,show ((read q).1,(read q).2)=read q from Prod.ext rfl rfl]
      exact backQ
    · rintro _ ⟨y,Y,rfl⟩
      have yo : (y,m y)∈O := ⟨Y,lipI y Y⟩
      have Wcl : (y,m y)∈closure W := Wpre.2 y Y
      have Tend := (wC _ yo).continuousAt (Oc.mem_nhds yo)
      have mem : write (y,m y)∈closure (write '' W) := by
        refine mem_closure_iff_nhds.mpr ?_
        intro L LN
        obtain ⟨z,Z,M⟩ := mem_closure_iff_nhds.mp Wcl _ (Tend.tendsto LN)
        exact ⟨write z,Z,⟨z,M,rfl⟩⟩
      have mem' : write (y,m y)∈closure (K∩side) :=
        closure_mono (show write '' W⊆K∩side by
          rw [←exactW]
          exact fun _ X=>⟨X.1.2,X.2⟩) mem
      exact ⟨⟨(writeMap _ yo).1,mem'⟩,fun S=>(lt_irrefl _) ((signI _ yo).1.mp S)⟩
  have econn : IsPreconnected ((U∩closure (K∩side))\side) := by
    rw [exactE]
    have ab : ContinuousOn (fun y=>|a y-b y|) V :=
      continuous_abs.comp_continuousOn (aC.sub bC)
    have sum : ContinuousOn (fun y=>(a y+b y+|a y-b y|)*(1/2)) V :=
      ((aC.add bC).add ab).mul continuousOn_const
    have MC : ContinuousOn m V := sum.congr (fun y _=>by
      change max (a y) (b y)=(a y+b y+|a y-b y|)*(1/2)
      rcases le_total (a y) (b y) with H|H
      · rw [max_eq_right H,abs_of_nonpos (sub_nonpos.mpr H)]
        ring
      · rw [max_eq_left H,abs_of_nonneg (sub_nonneg.mpr H)]
        ring)
    exact (convex_ball _ _).isPreconnected.image _ (wC.comp (continuous_id.continuousOn.prodMk MC)
      (fun y Y=>⟨Y,lipI y Y⟩))
  have wconn : IsPreconnected ((U∩K)∩side) := by
    rw [exactW]
    exact Wpre.1.image _ (wC.mono WO)
  exact ⟨⟨U,Uo,pU,δ,τ,hδ,hτ,a,b,⟨a₀,b₀⟩,⟨aS,bS⟩,⟨aC,bC⟩,write,read,
    by change e.symm (enter (0,0))=p; rw [e0,ep],wC,rC,writeMap,wLeft,exactW,exactE,wconn,econn⟩,UG⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_actual_tangent_for_both_true_signs_owns_the_whole_connected_half_room
