import TOD4_SCHAUDER_ACTUAL_COMPACT_SMOOTH_HOLDER_R3
import TOD4_HORIZON_ACTUAL_AFFINE_NONDERIV_SOURCE_R3

/-! The actual horizon nondivergence source is Hölder.
Only the source's true first coefficient derivatives and
the original Hölder graph slopes occur, not its Hessian. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_Holder_local_add
    (U : Set SpaceModel) (α a b : ℝ) (f g : SpaceModel→ℝ)
    (F : ActualGraphLocalScalarHolderBound U α a f)
    (G : ActualGraphLocalScalarHolderBound U α b g) :
    ActualGraphLocalScalarHolderBound U α (a+b) (fun x=>f x+g x) := by
  refine ⟨fun x hx=>(abs_add_le _ _).trans (add_le_add (F.1 x hx) (G.1 x hx)),?_⟩
  intro x hx y hy
  rw [show f x+g x-(f y+g y)=(f x-f y)+(g x-g y) by ring,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (F.2 x hx y hy) (G.2 x hx y hy))

theorem actualGraph_Holder_local_congr
    (U : Set SpaceModel) (α C : ℝ) (f g : SpaceModel→ℝ)
    (F : ActualGraphLocalScalarHolderBound U α C f) (E : EqOn f g U) :
    ActualGraphLocalScalarHolderBound U α C g := by
  exact ⟨fun x hx=>E hx ▸ F.1 x hx,fun x hx y hy=>E hx ▸ E hy ▸ F.2 x hx y hy⟩

theorem actualGraph_actual_coefficient_derivative_along_graph
    (a : SpaceModel×ℝ→ℝ) (u : SpaceModel→ℝ) (x : SpaceModel) (i : Ix3)
    (D : DifferentiableAt ℝ a (x,u x)) (U : DifferentiableAt ℝ u x) :
    chartDirectional (endUnitAxis i) (fun x=>a (x,u x)) x=
      fderiv ℝ a (x,u x) (endUnitAxis i,0)+
      fderiv ℝ u x (endUnitAxis i)*fderiv ℝ a (x,u x) (0,1) := by
  have h : HasFDerivAt (fun y=>a (y,u y))
      ((fderiv ℝ a (x,u x)).comp ((ContinuousLinearMap.id ℝ SpaceModel).prod (fderiv ℝ u x))) x :=
    D.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk U.hasFDerivAt)
  unfold chartDirectional
  rw [h.fderiv,ContinuousLinearMap.comp_apply]
  have e : (endUnitAxis i,fderiv ℝ u x (endUnitAxis i))=
      (endUnitAxis i,(0:ℝ))+fderiv ℝ u x (endUnitAxis i) • ((0:SpaceModel),(1:ℝ)) := by
    ext <;> simp
  change fderiv ℝ a (x,u x) (endUnitAxis i,fderiv ℝ u x (endUnitAxis i))=_
  rw [e,map_add,map_smul,smul_eq_mul]

theorem actualGraph_Holder_true_slope_derivative_from_raw
    (z : SpaceModel) (R α L : ℝ) (hR : R≤1/2) (hα : 0<α) (hα₁ : α≤1) (L₀ : 0≤L)
    (O K : Set (SpaceModel×ℝ)) (o : IsOpen O) (k : IsCompact K) (cv : Convex ℝ K) (s : K⊆O)
    (u : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ)
    (J : MapsTo (fun x=>(x,u x)) (closedBall z R) K)
    (lip : ∀ x∈closedBall z R,∀ y∈closedBall z R,‖(x,u x)-(y,u y)‖≤L*‖x-y‖)
    (U : ∀ x∈closedBall z R,DifferentiableAt ℝ u x)
    (V : ∀ x∈closedBall z R,∀ i,fderiv ℝ u x (endUnitAxis i)=v i x)
    (cv₀ : ℝ) (cv₀' : 0≤cv₀) (vH : ∀ i,ActualGraphLocalScalarHolderBound (closedBall z R) α cv₀ (v i))
    (a : SpaceModel×ℝ→ℝ) (ac : ContDiffOn ℝ 2 a O) (i : Ix3) :
    ∃ C≥0,ActualGraphLocalScalarHolderBound (closedBall z R) α C
      (chartDirectional (endUnitAxis i) (fun x=>a (x,u x))) := by
  let P := fun x=>(x,u x)
  let Uo := closedBall z R
  let f := fun p : SpaceModel×ℝ=>fderiv ℝ a p (endUnitAxis i,0)
  let g := fun p : SpaceModel×ℝ=>fderiv ℝ a p (0,1)
  have d := ac.fderiv_of_isOpen o (m:=1) (by norm_num)
  have fC : ContDiffOn ℝ 1 f O := d.clm_apply contDiffOn_const
  have gC : ContDiffOn ℝ 1 g O := d.clm_apply contDiffOn_const
  obtain ⟨Cf,Cf₀,hf⟩ := actualGraph_Holder_coefficient_from_smooth_actual_range Uo K k cv P
    f (fun x hx=>fC.contDiffAt (o.mem_nhds (s hx))) α L hα hα₁ L₀ J
    (actualGraph_compact_ball_diameter_at_most_one z R hR) lip
  obtain ⟨Cg,Cg₀,hg⟩ := actualGraph_Holder_coefficient_from_smooth_actual_range Uo K k cv P
    g (fun x hx=>gC.contDiffAt (o.mem_nhds (s hx))) α L hα hα₁ L₀ J
    (actualGraph_compact_ball_diameter_at_most_one z R hR) lip
  have X := actualGraph_local_scalar_Holder_product Uo α cv₀ Cg cv₀' Cg₀ (v i) (g∘P) (vH i) hg
  have T := actualGraph_Holder_local_add Uo α Cf _ (f∘P) _ hf X
  refine ⟨Cf+2*cv₀*Cg,by positivity,actualGraph_Holder_local_congr Uo α _ _ _ T ?_⟩
  intro x hx
  have h := actualGraph_actual_coefficient_derivative_along_graph a u x i
    ((ac.contDiffAt (o.mem_nhds (s (J hx)))).differentiableAt (by norm_num)) (U x hx)
  rw [V x hx i] at h
  exact h.symm

set_option maxHeartbeats 1400000 in
theorem actualGraph_Holder_true_affine_slope_source
    (z : SpaceModel) (R α L : ℝ) (hR : R≤1/2) (hα : 0<α) (hα₁ : α≤1) (L₀ : 0≤L)
    (O K : Set (SpaceModel×ℝ)) (o : IsOpen O) (k : IsCompact K) (cv : Convex ℝ K) (s : K⊆O)
    (u : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ)
    (J : MapsTo (fun x=>(x,u x)) (closedBall z R) K)
    (lip : ∀ x∈closedBall z R,∀ y∈closedBall z R,‖(x,u x)-(y,u y)‖≤L*‖x-y‖)
    (U : ∀ x∈closedBall z R,DifferentiableAt ℝ u x)
    (V : ∀ x∈closedBall z R,∀ i,fderiv ℝ u x (endUnitAxis i)=v i x)
    (cv₀ : ℝ) (cv₀' : 0≤cv₀) (vH : ∀ i,ActualGraphLocalScalarHolderBound (closedBall z R) α cv₀ (v i))
    (a : Ix3→Ix3→SpaceModel×ℝ→ℝ) (c : Ix3→SpaceModel×ℝ→ℝ)
    (aC : ∀ i j,ContDiffOn ℝ 2 (a i j) O) (cC : ∀ i,ContDiffOn ℝ 2 (c i) O) :
    let A := fun x i j=>a i j (x,u x)
    let C := fun i x=>c i (x,u x)
    ∃ B≥0,(∀ i j,ActualGraphLocalScalarHolderBound (closedBall z R) α B (fun x=>A x i j)) ∧
      ActualGraphLocalScalarHolderBound (closedBall z R) α B (actualGraphAffineSlopeSource A C v) := by
  intro A C
  let Uo := closedBall z R
  let P := fun x=>(x,u x)
  have AH (i j : Ix3) := actualGraph_Holder_coefficient_from_smooth_actual_range Uo K k cv P (a i j)
    (fun x hx=>((aC i j).contDiffAt (o.mem_nhds (s hx))).of_le (by norm_num))
    α L hα hα₁ L₀ J (actualGraph_compact_ball_diameter_at_most_one z R hR) lip
  have dA (i j : Ix3) := actualGraph_Holder_true_slope_derivative_from_raw z R α L hR hα hα₁ L₀ O K o k cv s
    u v J lip U V cv₀ cv₀' vH (a i j) (aC i j) i
  have dC (i : Ix3) := actualGraph_Holder_true_slope_derivative_from_raw z R α L hR hα hα₁ L₀ O K o k cv s
    u v J lip U V cv₀ cv₀' vH (c i) (cC i) i
  choose BA BA₀ BAh using AH
  choose Bda Bda₀ Bdah using dA
  choose Bdc Bdc₀ Bdch using dC
  let T := fun i j x=>chartDirectional (endUnitAxis i) (fun x=>A x i j) x*v j x
  let Kt := fun i j=>2*Bda i j*cv₀
  have Kt₀ (i j : Ix3) : 0≤Kt i j := mul_nonneg (mul_nonneg (by norm_num) (Bda₀ i j)) cv₀'
  have Th (i j : Ix3) : ActualGraphLocalScalarHolderBound Uo α (Kt i j) (T i j) :=
    actualGraph_local_scalar_Holder_product Uo α (Bda i j) cv₀ (Bda₀ i j) cv₀' _ _ (Bdah i j) (vH j)
  let d := fun i=> (∑ j : Ix3,Kt i j)+Bdc i
  have d₀ (i : Ix3) : 0≤d i := add_nonneg (Finset.sum_nonneg (fun j _=>Kt₀ i j)) (Bdc₀ i)
  have H (i : Ix3) := actualGraph_Holder_local_add Uo α _ (Bdc i) _ _
    (actualGraph_Holder_local_scalar_sum Uo α Finset.univ (Kt i) (T i) (fun j _=>Th i j)) (Bdch i)
  have dd := actualGraph_Holder_local_scalar_sum Uo α (Finset.univ : Finset Ix3) d _ (fun i _=>H i)
  have sg := actualGraph_Holder_local_scalar_scaled Uo α (∑ i : Ix3,d i) (-1) _ dd
  let S := ∑ i : Ix3,∑ j : Ix3,BA i j
  let B := S+∑ i : Ix3,d i
  have s₀ : 0≤S := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>BA₀ i j))
  have sm : 0≤∑ i : Ix3,d i := Finset.sum_nonneg (fun i _=>d₀ i)
  refine ⟨B,add_nonneg s₀ sm,?_,?_⟩
  · intro i j
    have e : BA i j≤S :=
      (Finset.single_le_sum (fun l _=>BA₀ i l) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun l _=>BA₀ k l)) (Finset.mem_univ i))
    exact actualGraph_Holder_local_mono_constant Uo α (BA i j) B
      (e.trans (le_add_of_nonneg_right sm)) _ (BAh i j)
  · have t : ActualGraphLocalScalarHolderBound Uo α (∑ i : Ix3,d i) (actualGraphAffineSlopeSource A C v) := by
      have s' : ActualGraphLocalScalarHolderBound Uo α (∑ i : Ix3,d i)
          (fun x=> -(∑ i : Ix3, ((∑ j : Ix3,T i j x)+
            chartDirectional (endUnitAxis i) (C i) x))) := by
        simpa only [abs_neg,abs_one,one_mul,neg_one_mul] using sg
      exact actualGraph_Holder_local_congr Uo α _ _ _ s' (fun _ _=>rfl)
    exact actualGraph_Holder_local_mono_constant Uo α _ B (le_add_of_nonneg_left s₀) _ t

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_Holder_local_add
#print axioms EMClassification.Tod4.actualGraph_Holder_local_congr
#print axioms EMClassification.Tod4.actualGraph_actual_coefficient_derivative_along_graph
#print axioms EMClassification.Tod4.actualGraph_Holder_true_slope_derivative_from_raw
#print axioms EMClassification.Tod4.actualGraph_Holder_true_affine_slope_source
