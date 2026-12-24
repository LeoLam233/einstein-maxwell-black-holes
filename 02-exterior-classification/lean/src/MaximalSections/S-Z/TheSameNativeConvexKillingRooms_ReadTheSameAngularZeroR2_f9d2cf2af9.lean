import C30RTod5TheActualAngularChartPotentialsAndItsOwnModTwoFillingsGiveOneContinuousAnchoredPrimitiveAndRealCriticalMark
import C30RTod5TheOriginalAngularAreaContractionRespectsEitherTrueChartHandednessWithTheSameMetricAndVelocityR3
import TOD2_FORWARD_KN_ACTUAL_THE_PHYSICAL_STEREOGRAPHIC_TRANSITION_GIVES_LOCALLY_CONSTANT_PRIMITIVE_DIFFERENCES_AND_AN_ANGULAR_ZERO_ON_THE_SAME_COMPACT_SHEET_M49

namespace EMClassification.Tod4
open Set Filter Function
open EMClassification.Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "A₂" => EuclideanSpace ℝ (Fin 2)

/-- Keep exactly the original Killing motion and the original nonround
metric in each of the actual convex rooms. Their physical handedness
signs reconcile arbitrary native chart choices. The true mod-two filled
cycles of this same angle eliminate all real periods and hence force a
zero in every chart through one actual label. -/
theorem c30rTod5_the_original_nonround_angular_Killing_flow_has_one_true_critical_mark_from_its_own_signed_chart_potentials_and_real_filled_cycles
    {C : Type*} [MetricSpace C] [CompactSpace C] [LocallyPathConnectedSpace C] [PathConnectedSpace C]
    (b : C) (e : C→OpenPartialHomeomorph C A₂)
    (owns : ∀ i,i∈(e i).source) (conv : ∀ i,Convex ℝ (e i).target)
    (R : ∀ i, KNActualHorizonAngularKillingRoom (e i).target)
    (P : ℝ→C→C) (P0 : ∀ x,P 0 x=x) (PC : ∀ x,ContinuousAt (fun t : ℝ=>P t x) 0)
    (read : ∀ i x,x∈(e i).source →
      HasDerivAt (fun t : ℝ=>e i (P t x)) (c30rTod5NativeAreaVelocity (R i) (e i x)) 0)
    (ε : C→ℝ) (sign : ∀ i,ε i=1∨ε i= -1)
    (J : C→C→A₂→(A₂→L[ℝ]A₂))
    (trans : ∀ i j z,z∈(e i).target → (e i).symm z∈(e j).source →
       HasFDerivAt (e j ∘ (e i).symm) (J i j z) z ∧
       0<ε i*(c30rTod5NativeAngularJacobian (J i j z)).det*ε j ∧
       c30rTod5NativeAngularGram (R i) z=(c30rTod5NativeAngularJacobian (J i j z)).transpose*
         c30rTod5NativeAngularGram (R j) (e j ((e i).symm z))*c30rTod5NativeAngularJacobian (J i j z))
    (filled : ∀ z : NativeChain C 1,nativeDel1 C z=0→∃v : NativeChain C 2,nativeDel2 C v=z) :
    ∃ f : C→ℝ,f b=0 ∧ Continuous f ∧
      (∀ i x,x∈(e i).source → HasFDerivAt (f∘(e i).symm)
        (ε i•knActualHorizonRoomAreaCovector (R i) (e i x)) (e i x)) ∧
      ∃ x:C,∀ i,x∈(e i).source → HasDerivAt (fun t : ℝ=>e i (P t x)) 0 0 := by
  classical
  have vel (i j : C) (z : A₂) (Z : z∈(e i).target) (Y : (e i).symm z∈(e j).source) :
      J i j z (c30rTod5NativeAreaVelocity (R i) z)=c30rTod5NativeAreaVelocity (R j) (e j ((e i).symm z)) := by
    let E := e i
    let F := e j
    let x := E.symm z
    have X : x∈E.source := E.map_target Z
    have eq : E x=z := E.right_inv Z
    have h0 : (fun t : ℝ=>E (P t x)) 0=z := (congrArg E (P0 x)).trans eq
    have d0 : HasFDerivAt (F∘E.symm) (J i j z) ((fun t : ℝ=>E (P t x)) 0) := by
      rw [h0]
      exact (trans i j z Z Y).1
    have di : HasDerivAt (fun t : ℝ=>E (P t x)) (c30rTod5NativeAreaVelocity (R i) z) 0 := by
      have di' := read i x X
      change HasDerivAt (fun t : ℝ=>E (P t x)) (c30rTod5NativeAreaVelocity (R i) (E x)) 0 at di'
      rwa [eq] at di'
    have dj := d0.comp_hasDerivAt 0 di
    have X₀ : P 0 x∈E.source := by rwa [P0]
    have loc := (PC x).eventually (E.open_source.mem_nhds X₀)
    have ed : (fun t : ℝ=>F (P t x))=ᶠ[𝓝 (0:ℝ)] (F∘E.symm)∘(fun t : ℝ=>E (P t x)) := by
      filter_upwards [loc] with t T
      simp only [Function.comp_apply,E.left_inv T]
    exact (dj.congr_of_eventuallyEq ed).unique (read j x Y)
  let cov (i : C) (z : A₂) : A₂→L[ℝ]ℝ := ε i•knActualHorizonRoomAreaCovector (R i) z
  have covChange (i j : C) (z : A₂) (Z : z∈(e i).target) (Y : (e i).symm z∈(e j).source) :
      cov i z=(cov j (e j ((e i).symm z))).comp (J i j z) := by
    obtain ⟨_,sg,G⟩ := trans i j z Z Y
    exact (c30rTod5_the_actual_handedness_of_two_original_angular_charts_transports_their_literal_area_contraction_on_the_same_physical_overlap
      (R i) (R j) z (e j ((e i).symm z)) (J i j z) (ε i) (ε j) (sign i) (sign j) sg G (vel i j z Z Y)).2
  choose a da using fun i=>
    kn_actual_the_measured_nonround_metric_and_its_own_angular_Killing_field_construct_a_genuine_area_potential_in_their_original_convex_room
      (e i).open_target (conv i) (R i)
  let p (i : C) (z : A₂) : ℝ := ε i•a i z
  have dp (i : C) (z : A₂) (Z : z∈(e i).target) : HasFDerivAt (p i) (cov i z) z :=
    (da i z Z).const_smul (ε i)
  let R₀ : C→C→ℝ := fun i=>p i∘e i
  have germ (i j x : C) (X : x∈(e i).source∩(e j).source) :
      (fun y=>R₀ i y-R₀ j y)=ᶠ[𝓝 x] fun _=>R₀ i x-R₀ j x := by
    let E := e i
    let F := e j
    let O := E.target∩E.symm ⁻¹' F.source
    have Oop : IsOpen O := E.continuousOn_symm.isOpen_inter_preimage E.open_target F.open_source
    have exj : E.symm (E x)∈F.source := by simpa only [E.left_inv X.1] using X.2
    have ex : E x∈O := ⟨E.map_source X.1,exj⟩
    have der (z : A₂) (Z : z∈O) : HasFDerivAt (p j∘(F∘E.symm)) (cov i z) z := by
      rw [covChange i j z Z.1 Z.2]
      exact (dp j (F (E.symm z)) (F.map_source Z.2)).comp z (trans i j z Z.1 Z.2).1
    have G := kn_actual_same_true_angular_differential_has_constant_difference_on_a_neighborhood_in_the_plane
      O Oop (p i) (p j∘(F∘E.symm)) (cov i) (fun z Z=>dp i z Z.1) der (E x) ex
    have T := G.comp_tendsto (E.continuousOn.continuousAt (E.open_source.mem_nhds X.1))
    filter_upwards [T,E.open_source.eventually_mem X.1] with y U V
    simpa only [R₀,Function.comp_apply,E.left_inv X.1,E.left_inv V] using U
  let L : LocalPrimitiveCover C := ⟨fun i=>(e i).source,fun i=>(e i).open_source,owns,R₀,germ⟩
  have cont (i : C) : ContinuousOn (L.p i) (L.U i) := by
    have d : ContinuousOn (p i) (e i).target := fun z Z=>(dp i z Z).continuousAt.continuousWithinAt
    exact d.comp (e i).continuousOn (e i).mapsTo
  obtain ⟨f,fb,fc,F⟩ :=
    c30rTod5_the_same_native_angular_local_primitives_and_actual_mod_two_filled_cycles_pay_one_anchored_global_potential_with_exact_local_germs
      b L cont filled
  have dF (i x : C) (X : x∈(e i).source) : HasFDerivAt (f∘(e i).symm) (cov i (e i x)) (e i x) := by
    let E := e i
    let z := E x
    have Z : z∈E.target := E.map_source X
    have T : Tendsto E.symm (𝓝 z) (𝓝 x) := by
      have h := (E.continuousOn_symm.continuousAt (E.open_target.mem_nhds Z)).tendsto
      rwa [show E.symm z=x from E.left_inv X] at h
    obtain ⟨k,K⟩ := F i x X
    have read' : f∘E.symm=ᶠ[𝓝 z] fun y=>p i y+k := by
      filter_upwards [K.comp_tendsto T,E.open_target.eventually_mem Z] with y U V
      change f (E.symm y)=p i (E (E.symm y))+k at U
      rwa [E.right_inv V] at U
    exact ((dp i z Z).add_const k).congr_of_eventuallyEq read'
  obtain ⟨x,_,mx⟩ := (isCompact_univ : IsCompact (univ : Set C)).exists_isMaxOn
    ⟨b,mem_univ _⟩ fc.continuousOn
  let E := e x
  let z := E x
  have Z : z∈E.target := E.map_source (owns x)
  have xR : E.symm z=x := E.left_inv (owns x)
  have ml : IsLocalMax (f∘E.symm) z := by
    change ∀ᶠ y in 𝓝 z,f (E.symm y)≤f (E.symm z)
    rw [xR]
    exact Eventually.of_forall (fun y=>mx (mem_univ (E.symm y)))
  have zeroCov : cov x z=0 := (dF x x (owns x)).fderiv.symm.trans ml.fderiv_eq_zero
  have bareCov : knActualHorizonRoomAreaCovector (R x) z=0 := by
    change ε x•knActualHorizonRoomAreaCovector (R x) z=0 at zeroCov
    rcases sign x with s|s
    · simpa only [s,one_smul] using zeroCov
    · have h : ((-1:ℝ)•knActualHorizonRoomAreaCovector (R x) z)=0 := by
        simpa only [s] using zeroCov
      exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  let ρ := knActualHorizonRoomArea (R x) z
  have rp : 0<ρ := Real.sqrt_pos.2 (by simpa only [pow_two] using (R x).good z Z)
  have z₁ := congrArg (fun F:A₂→L[ℝ]ℝ=>F (knActualAngularAxis 1)) bareCov
  have z₀ := congrArg (fun F:A₂→L[ℝ]ℝ=>F (knActualAngularAxis 0)) bareCov
  change -(ρ*(R x).v z)*(knActualAngularAxis 1) 0+(ρ*(R x).u z)*(knActualAngularAxis 1) 1=0 at z₁
  change -(ρ*(R x).v z)*(knActualAngularAxis 0) 0+(ρ*(R x).u z)*(knActualAngularAxis 0) 1=0 at z₀
  have u0 : ρ*(R x).u z=0 := by simpa [knActualAngularAxis,EuclideanSpace.single_apply] using z₁
  have v0 : ρ*(R x).v z=0 := by simpa [knActualAngularAxis,EuclideanSpace.single_apply] using z₀
  have V0 : c30rTod5NativeAreaVelocity (R x) z=0 := by
    simp [c30rTod5NativeAreaVelocity,(mul_eq_zero.mp u0).resolve_left rp.ne',
      (mul_eq_zero.mp v0).resolve_left rp.ne']
  refine ⟨f,fb,fc,dF,x,?_⟩
  intro i X
  have Y : E.symm z∈(e i).source := by rwa [xR]
  have h := vel x i z Z Y
  rw [V0,map_zero,xR] at h
  simpa only [←h] using read i x X

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_nonround_angular_Killing_flow_has_one_true_critical_mark_from_its_own_signed_chart_potentials_and_real_filled_cycles