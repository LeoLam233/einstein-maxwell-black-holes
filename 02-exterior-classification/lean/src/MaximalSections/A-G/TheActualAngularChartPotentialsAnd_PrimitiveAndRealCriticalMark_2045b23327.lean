import C30RTod5TheSameOriginalAngularLocalPrimitiveCoverDefinesAdditiveRealContinuationOnActualPathHomotopyClassesR4
import C30RTod5TheActualCompactAngularPrimitiveRoomsPutEveryTrueClosedPathLiftDisplacementInOneFinitelyGeneratedIntegerGroupR2
import C30RSeatSpin.OriginalPhysicalTheSameAngularPathPeriodsAndTheirOwnGenuineModTwoChainsDetermineOneAnchoredPrimitive
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace EMClassification.Tod4
open Set Function Filter
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "Pq" => Path.Homotopic.Quotient

/-- The local chart potentials and the mod-two fillings refer to the same
compact physical angle, not to a substituted simply connected model. The
genuine path lift makes one finite set of chart shifts enough; the native
chain argument then removes every real transition period. -/
theorem c30rTod5_the_same_native_angular_local_primitives_and_actual_mod_two_filled_cycles_pay_one_anchored_global_potential_with_exact_local_germs
    {C : Type*} [MetricSpace C] [CompactSpace C]
    [LocallyPathConnectedSpace C] [PathConnectedSpace C]
    (b : C) (A : LocalPrimitiveCover C) (pc : ∀ i,ContinuousOn (A.p i) (A.U i))
    (filled : ∀ z : NativeChain C 1,nativeDel1 C z=0→∃v : NativeChain C 2,nativeDel2 C v=z) :
    ∃ f : C→ℝ, f b=0 ∧ Continuous f ∧
      ∀ i x,x∈A.U i→∃ k : ℝ, f=ᶠ[𝓝 x] (fun y=>A.p i y+k) := by
  obtain ⟨J⟩ :=
    c30rTod5_the_same_original_local_primitive_cover_owns_an_additive_real_path_integral_before_any_global_primitive_or_simply_connectedness A
  obtain ⟨S,finite⟩ :=
    c30rTod5_the_original_compact_angular_primitive_has_a_single_finite_integer_group_for_all_its_closed_path_displacements A
  have eqrev {x y : C} (q : Pq x y) : J.increment q.symm= -J.increment q := by
    have h := J.trans q q.symm
    rw [Path.Homotopic.Quotient.trans_symm,J.refl] at h
    linarith only [h]
  have envelope (q : Pq b b) : J.increment q∈AddSubgroup.closure (S : Set ℝ) := by
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    obtain ⟨v,E,L⟩ := J.localRead p
    rw [←E]
    exact finite (fun t=>p t) p.continuous v L 1 0 (p.target.trans p.source.symm)
  obtain ⟨_,f,fb,T⟩ :=
    the_same_true_angular_path_period_with_finitely_generated_real_range_is_its_own_anchored_vertex_difference
      b (@J.increment) (@J.trans) (@eqrev) (J.refl b) S envelope filled
  have germ (i x : C) (X : x∈A.U i) :
      ∃ k : ℝ, f=ᶠ[𝓝 x] fun y=>A.p i y+k := by
    refine ⟨f x-A.p i x,?_⟩
    filter_upwards [((A.open_U i).pathComponentIn x).mem_nhds (mem_pathComponentIn_self X)] with y Y
    obtain ⟨p,hp⟩ : JoinedIn (A.U i) x y := Y
    have E := c30rTod5_an_actual_angular_path_integral_reads_one_original_local_primitive_on_any_path_staying_in_that_room J p i hp
    rw [T] at E
    linarith only [E]
  refine ⟨f,fb,continuous_iff_continuousAt.mpr (fun x=>?_),germ⟩
  obtain ⟨k,K⟩ := germ x x (A.mem_U x)
  have P := (pc x).continuousAt ((A.open_U x).mem_nhds (A.mem_U x))
  exact (P.add continuousAt_const).congr_of_eventuallyEq K

/-- At a genuine maximum the actual signed area pairing vanishes. Only
nonzero density is needed: the orientation of the actual native room can
be either sign, and no standard spherical chart is used. -/
theorem c30rTod5_the_same_native_angular_potential_has_a_true_velocity_zero_from_its_original_signed_area_derivative
    {C : Type*} [MetricSpace C] [CompactSpace C] [LocallyPathConnectedSpace C]
    [PathConnectedSpace C] (b : C) (A : LocalPrimitiveCover C)
    (pc : ∀ i,ContinuousOn (A.p i) (A.U i))
    (filled : ∀ z : NativeChain C 1,nativeDel1 C z=0→∃v : NativeChain C 2,nativeDel2 C v=z)
    (e : C→OpenPartialHomeomorph C (ℝ×ℝ)) (owns : ∀ q,q∈(e q).source)
    (D : C→(ℝ×ℝ)→L[ℝ]ℝ) (density : C→ℝ) (dne : ∀ q,density q≠0)
    (V : C→(ℝ×ℝ))
    (read : ∀ q,HasFDerivAt (A.p q∘(e q).symm) (D q) (e q q))
    (row : ∀ q w,D q w=density q*((V q).1*w.2-(V q).2*w.1)) :
    ∃ f : C→ℝ, f b=0 ∧ Continuous f ∧
      (∀ q,HasFDerivAt (f∘(e q).symm) (D q) (e q q)) ∧ ∃ q,V q=0 := by
  obtain ⟨f,fb,fc,fg⟩ :=
    c30rTod5_the_same_native_angular_local_primitives_and_actual_mod_two_filled_cycles_pay_one_anchored_global_potential_with_exact_local_germs
      b A pc filled
  have F (q : C) : HasFDerivAt (f∘(e q).symm) (D q) (e q q) := by
    let E := e q
    let z := E q
    have Z : z∈E.target := E.map_source (owns q)
    have T : Tendsto E.symm (𝓝 z) (𝓝 q) := by
      have h := (E.continuousOn_symm.continuousAt (E.open_target.mem_nhds Z)).tendsto
      rwa [show E.symm z=q from E.left_inv (owns q)] at h
    obtain ⟨k,K⟩ := fg q q (A.mem_U q)
    exact ((read q).add_const k).congr_of_eventuallyEq (K.comp_tendsto T)
  obtain ⟨x,_,mx⟩ := (isCompact_univ : IsCompact (univ : Set C)).exists_isMaxOn
    ⟨b,mem_univ _⟩ fc.continuousOn
  let E := e x
  let z := E x
  have L : IsLocalMax (f∘E.symm) z := by
    change ∀ᶠ y in 𝓝 z,f (E.symm y)≤f (E.symm z)
    rw [show E.symm z=x from E.left_inv (owns x)]
    exact Eventually.of_forall (fun y=>mx (mem_univ (E.symm y)))
  have zD : D x=0 := (F x).fderiv.symm.trans L.fderiv_eq_zero
  have r₁ := row x ((0,1):ℝ×ℝ)
  have r₂ := row x ((1,0):ℝ×ℝ)
  change D x (0,1)=density x*((V x).1*1-(V x).2*0) at r₁
  change D x (1,0)=density x*((V x).1*0-(V x).2*1) at r₂
  rw [zD,ContinuousLinearMap.zero_apply,mul_one,mul_zero,sub_zero] at r₁
  rw [zD,ContinuousLinearMap.zero_apply,mul_zero,mul_one,zero_sub] at r₂
  refine ⟨f,fb,fc,F,x,Prod.ext ?_ ?_⟩
  · exact (mul_eq_zero.mp r₁.symm).resolve_left (dne x)
  · exact neg_eq_zero.mp ((mul_eq_zero.mp r₂.symm).resolve_left (dne x))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_native_angular_local_primitives_and_actual_mod_two_filled_cycles_pay_one_anchored_global_potential_with_exact_local_germs
#print axioms EMClassification.Tod4.c30rTod5_the_same_native_angular_potential_has_a_true_velocity_zero_from_its_original_signed_area_derivative