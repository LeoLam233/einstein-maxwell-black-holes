import integration_tod3.RecoveryActualGreenRadialTests

/-! Finance the exact finite Green cutoff. On a shell only its own
factor varies; all the others are identically one on that derivative
support. Thus the distributional Green identity splits into actual
separate outgoing and incoming radial tests. -/
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory Metric Function Tod4 SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_MP_cutoff_product_derivative_disjoint
    {I : Type*} [DecidableEq I] (P : Finset I) (χ : I→SpaceModel→ℝ) (x : SpaceModel)
    (H : ∀ i∈P,DifferentiableAt ℝ (χ i) x)
    (formed : ∀ i∈P,∀ j∈P,j≠i→fderiv ℝ (χ i) x≠0→χ j x=1) :
    fderiv ℝ (fun y=>∏ i∈P,χ i y) x=∑ i∈P,fderiv ℝ (χ i) x := by
  have E := fderiv_finsetProd (u:=P) H
  change fderiv ℝ (fun y=>∏ i∈P,χ i y) x=_ at E
  rw [E]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : fderiv ℝ (χ i) x=0
  · rw [h,smul_zero]
  · have one : (∏ j∈P.erase i,χ j x)=1 :=
      Finset.prod_eq_one (fun j hj=>
        formed i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj) h)
    rw [one,one_smul]

theorem actual_MP_cutoff_current_test_partition
    {I : Type*} [DecidableEq I] (P : Finset I) (χ : I→SpaceModel→ℝ)
    (J : Ix3→SpaceModel→ℝ) (x : SpaceModel)
    (H : ∀ i∈P,DifferentiableAt ℝ (χ i) x)
    (formed : ∀ i∈P,∀ j∈P,j≠i→fderiv ℝ (χ i) x≠0→χ j x=1) :
    actualMPCurrentTest J (fun y=>∏ i∈P,χ i y) x=∑ i∈P,actualMPCurrentTest J (χ i) x := by
  unfold actualMPCurrentTest normCutSpatialPartial
  rw [actual_MP_cutoff_product_derivative_disjoint P χ x H formed]
  simp only [_root_.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem actual_MP_local_gradient_test_integrable
    (Ω K : Set SpaceModel) (O : IsOpen Ω) (Kc : IsCompact K) (KO : K⊆Ω)
    (J : Ix3→SpaceModel→ℝ) (χ : SpaceModel→ℝ) (H : ContDiff ℝ 1 χ)
    (Jc : ∀ i,ContinuousOn (J i) Ω) (off : ∀ x∉K,fderiv ℝ χ x=0) :
    Integrable (actualMPCurrentTest J χ) volume := by
  let V := actualMPCurrentTest J χ
  have loc (x : SpaceModel) (hx : x∈Ω) : ContinuousAt V x := by
    let f := fun i (y : SpaceModel)=>normCutSpatialPartial χ y i*J i y
    have l (i : Ix3) : ContinuousAt (f i) x := by
      have dc : Continuous (fun y=>normCutSpatialPartial χ y i) :=
        ((H.fderiv_right (m:=0) (by simp)).clm_apply contDiff_const).continuous
      exact dc.continuousAt.mul ((Jc i).continuousAt (O.mem_nhds hx))
    have ff (S : Finset Ix3) : ContinuousAt (fun y=>∑ i∈S,f i y) x := by
      classical
      induction S using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (show ContinuousAt (fun _ : SpaceModel=>(0:ℝ)) x from continuousAt_const)
      | @insert i S hi ih =>
        have H := (l i).add ih
        change ContinuousAt (fun y=>f i y+∑ j∈S,f j y) x at H
        simpa only [Finset.sum_insert hi] using H
    exact ff Finset.univ
  have Z (x : SpaceModel) (hx : x∉K) : V x=0 := by
    unfold V actualMPCurrentTest normCutSpatialPartial
    rw [off x hx]
    simp
  have Vc : Continuous V := continuous_iff_continuousAt.mpr fun x=>by
    by_cases h : x∈Ω
    · exact loc x h
    · have E : V=ᶠ[𝓝 x](fun _=>(0:ℝ)) :=
        (Kc.isClosed.isOpen_compl.eventually_mem (show x∈Kᶜ from fun y=>h (KO y))).mono Z
      exact continuousAt_const.congr E.symm
  have Vκ : HasCompactSupport V := Kc.of_isClosed_subset (isClosed_tsupport V)
    (closure_minimal (fun x hx=>by by_contra e; exact hx (Z x e)) Kc.isClosed)
  exact Vc.integrable_of_hasCompactSupport Vκ

theorem actual_MP_Green_assembled_cutoff_balance
    {I : Type*} [DecidableEq I] (P : Finset I) (χ : I→SpaceModel→ℝ)
    (Ω : Set SpaceModel) (O : IsOpen Ω) (G V : SpaceModel→ℝ)
    (χs : ∀ i∈P,ContDiff ℝ 1 (χ i))
    (cutCompact : HasCompactSupport (fun y=>∏ i∈P,χ i y))
    (cutInside : tsupport (fun y=>∏ i∈P,χ i y)⊆Ω)
    (H₁ : ContDiffOn ℝ 2 G Ω) (H₂ : ContDiffOn ℝ 2 V Ω)
    (harmG : ∀ x∈Ω,actualMPWrittenLaplacian G x=0)
    (harmV : ∀ x∈Ω,actualMPWrittenLaplacian V x=0)
    (other : ∀ x,∀ i∈P,∀ j∈P,j≠i→fderiv ℝ (χ i) x≠0→χ j x=1)
    (K : I→Set SpaceModel) (Kc : ∀ i∈P,IsCompact (K i)) (sub : ∀ i∈P,K i⊆Ω)
    (cutJets : ∀ i∈P,∀ x∉K i,fderiv ℝ (χ i) x=0) :
    (∑ i∈P,∫ x,actualMPCurrentTest (actualMPWrittenGreenCurrent G V) (χ i) x)=0 := by
  let J := actualMPWrittenGreenCurrent G V
  let χT := fun y=>∏ i∈P,χ i y
  have CS (S : Finset I) (hs : ∀ i∈S,ContDiff ℝ 1 (χ i)) :
      ContDiff ℝ 1 (fun y=>∏ i∈S,χ i y) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contDiff_const (c:=(1:ℝ)))
    | @insert i S hi ih =>
      simpa only [Finset.prod_insert hi] using (hs i (Finset.mem_insert_self i S)).mul
        (ih (fun j hj=>hs j (Finset.mem_insert_of_mem hj)))
  have DC : ContDiff ℝ 1 χT := CS P χs
  have HJ (i : Ix3) : ContinuousOn (J i) Ω := by
    intro x hx
    exact (actual_MP_written_Green_current_local_C1 G V x
      ((H₁ x hx).contDiffAt (O.mem_nhds hx)) ((H₂ x hx).contDiffAt (O.mem_nhds hx))
      i).continuousAt.continuousWithinAt
  have integrable (i : I) (hi : i∈P) : Integrable (actualMPCurrentTest J (χ i)) :=
    actual_MP_local_gradient_test_integrable Ω (K i) O (Kc i hi) (sub i hi) J (χ i) (χs i hi)
      HJ (cutJets i hi)
  have W := actual_MP_Green_cutoff_weak_flux Ω O G V χT DC cutCompact cutInside H₁ H₂ harmG harmV
  change (∫ x,actualMPCurrentTest J χT x)=0 at W
  have E : actualMPCurrentTest J χT=(fun x=>∑ i∈P,actualMPCurrentTest J (χ i) x) :=
    funext (fun x=>actual_MP_cutoff_current_test_partition P χ J x
      (fun i hi=>(χs i hi).differentiable one_ne_zero x) (other x))
  rw [E,integral_finsetSum _ integrable] at W
  exact W

#print axioms actual_MP_cutoff_product_derivative_disjoint
#print axioms actual_MP_local_gradient_test_integrable
#print axioms actual_MP_Green_assembled_cutoff_balance
end
end EMClassification.Tod3.Recovery
