import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_LINEAR_LOCAL_FIXED_WINDOWS_R2
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_BOX_ATLAS_R5
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_GLOBAL_HEIGHT_COVER

/-! Select one actual finite atlas after fixing the physical
operator but before any load and approximating solution.
The same L² term on the compact manifold replaces the height
supremum in every one of the true chart estimates. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators BoundedContinuousFunction ENNReal
noncomputable section
variable {B : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [CompactSpace B]

theorem actualFilling_finite_fixed_boxes_height_jets_and_ordered_radii
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (R : B→ℝ) (α : ℝ)
    (a : B→SpaceModel→Matrix Ix3 Ix3 ℝ) (b : B→Ix3→SpaceModel→ℝ)
    (R₀ : ∀ p,0<R p)
    (inside : ∀ p,closedBall (A.chart p p) (2*R p)⊆(A.chart p).target)
    (W : ∀ p,ActualFillingFixedLinearWindow (A.chart p p) (R p) α (a p) (b p)) :
    ∃ (N : Finset B) (H : ActualFillingHolderAtlas B N),∃ c>0,
      (∀ i,H.chart i=A.chart i.val) ∧
      (∀ i,∃ r>0,r≤R i.val/2 ∧ H.core i=closedBall (A.chart i.val i.val) r) ∧
      ∀ (u : B→ᵇℝ) (f : B→SpaceModel→ℝ) (S E : ℝ),0<S→0≤E→
        Integrable (fun x=>(u x)^2) A.volume→(∫ x,(u x)^2 ∂A.volume)≤E^2→
        (∀ p∈N,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (ball (A.chart p p) (2*R p))) →
        (∀ p∈N,ActualGraphLocalScalarHolderBound (ball (A.chart p p) (R p)) α S (f p)) →
        (∀ p∈N,∀ x∈ball (A.chart p p) (R p),
          actualNewtonMatrixContraction (a p) (graphCoreHessian (u∘(A.chart p).symm)) x=
            actualGraphDriftCorrectedLoad (f p) (b p) (u∘(A.chart p).symm) x) →
        ‖u‖≤c*(S+E) ∧
        ∀ i : N,
          let v := u∘(H.chart i).symm
          ActualGraphLocalScalarHolderBound (H.core i) α (c*(S+E)) v ∧
          (∀ j,ActualGraphLocalScalarHolderBound (H.core i) α (c*(S+E)) (graphDir (endUnitAxis j) v)) ∧
          ∀ j k,ActualGraphLocalScalarHolderBound (H.core i) α (c*(S+E))
            (fun x=>graphCoreHessian v x j k) := by
  classical
  let r := fun p=>min (W p).oscRadius (W p).jetRadius
  have rp (p : B) : 0<r p := lt_min (W p).oscPos (W p).jetPos
  have rO (p : B) : r p≤(W p).oscRadius := min_le_left _ _
  have rJ (p : B) : r p≤(W p).jetRadius := min_le_right _ _
  have rT (p : B) : closedBall (A.chart p p) (r p)⊆(A.chart p).target :=
    (closedBall_subset_closedBall (rJ p)).trans
      ((closedBall_subset_closedBall ((W p).jet_le.trans (by linarith only [R₀ p]))).trans (inside p))
  let O := fun p=>(A.chart p).source∩(A.chart p) ⁻¹' ball (A.chart p p) (r p)
  have Oo (p : B) : IsOpen (O p) :=
    (A.chart p).continuousOn.isOpen_inter_preimage (A.chart p).open_source isOpen_ball
  have OP (p : B) : p∈O p := ⟨A.memSource p,mem_ball_self (rp p)⟩
  obtain ⟨N,cover⟩ := isCompact_univ.elim_finite_subcover O Oo (fun p _=>mem_iUnion.mpr ⟨p,OP p⟩)
  have find (x : B) : ∃ p∈N,x∈O p := by
    obtain ⟨p,P⟩ := mem_iUnion.mp (cover (mem_univ x))
    obtain ⟨hp,hx⟩ := mem_iUnion.mp P
    exact ⟨p,hp,hx⟩
  have N₀ : N.Nonempty := by
    obtain ⟨p,hp,_⟩ := find (Classical.choice (inferInstance : Nonempty B))
    exact ⟨p,hp⟩
  let H : ActualFillingHolderAtlas B N :=
    { chart:=fun p=>A.chart p.val
      core:=fun p=>closedBall (A.chart p.val p.val) (r p.val)
      core_in_target:=fun p=>rT p.val
      cover:=fun x=>by
        obtain ⟨p,hp,hx⟩ := find x
        refine ⟨⟨p,hp⟩,hx.1,?_⟩
        exact (isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall) hx.2 }
  let μ := A.volume
  let vol := fun p=>(μ (O p)).toReal
  have vp (p : B) : 0<vol p := ENNReal.toReal_pos
    (actualGraph_physical_atlas_open_positive A (O p) (Oo p) ⟨p,OP p⟩).ne'
    (measure_ne_top μ (O p))
  let d := N.inf' N₀ vol
  have d₀ : 0<d := (Finset.lt_inf'_iff _).2 (fun p _=>vp p)
  let vC := 1+2/Real.sqrt d
  have vC₀ : 0<vC := by dsimp [vC]; positivity
  let J := ∑ p∈N,(W p).price
  have J₀ : 0≤J := Finset.sum_nonneg (fun p _=>(W p).priceNonneg)
  let C := vC+J*(vC+1)
  have C₀ : 0<C := by dsimp [C]; positivity
  refine ⟨N,H,C,C₀,fun _=>rfl,fun i=>⟨r i.val,rp i.val,(rJ i.val).trans (W i.val).jet_le,rfl⟩,?_⟩
  intro u f S E S₀ E₀ UI UE uC fH eq
  have localPrice (p : B) (hp : p∈N) := (W p).estimate _ (f p) ‖u‖ S
    (norm_nonneg _) S₀ (uC p hp) (fun x _=>by simpa only [Function.comp_apply,Real.norm_eq_abs] using u.norm_coe_le_norm ((A.chart p).symm x))
    (fH p hp) (eq p hp)
  have height : ‖u‖≤S+2*Real.sqrt ((∫ x,(u x)^2 ∂μ)/d) := by
    apply actualFilling_absorb_global_height_using_same_L2 μ u UI d S d₀ S₀.le
    intro x
    obtain ⟨p,hp,hx⟩ := find x
    refine ⟨O p,(Oo p).measurableSet,Finset.inf'_le _ hp,?_⟩
    intro y hy
    have osc := (localPrice p hp).1 (A.chart p x)
      (closedBall_subset_closedBall (rO p) (ball_subset_closedBall hx.2))
      (A.chart p y) (closedBall_subset_closedBall (rO p) (ball_subset_closedBall hy.2))
    change |u ((A.chart p).symm (A.chart p x))-u ((A.chart p).symm (A.chart p y))|≤_ at osc
    rwa [(A.chart p).left_inv hx.1,(A.chart p).left_inv hy.1] at osc
  have sqrtP : Real.sqrt ((∫ x,(u x)^2 ∂μ)/d)≤E/Real.sqrt d := by
    have p := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right UE d₀.le)
    rwa [Real.sqrt_div (sq_nonneg E),Real.sqrt_sq E₀] at p
  have hb : ‖u‖≤vC*(S+E) := by
    have D₀ : 0≤2/Real.sqrt d := by positivity
    have J := height.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left sqrtP (by norm_num)))
    calc
      _ ≤ S+(2/Real.sqrt d)*E := J.trans_eq (by ring)
      _ ≤ _ := by dsimp [vC];nlinarith only [mul_nonneg D₀ S₀.le,E₀]
  have Splus : 0≤S+E := add_nonneg S₀.le E₀
  refine ⟨hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) Splus),?_⟩
  intro i
  let p := i.val
  have K : (W p).price≤J := Finset.single_le_sum (fun j _=>(W j).priceNonneg) i.property
  have uS : ‖u‖+S≤(vC+1)*(S+E) := by nlinarith only [hb,E₀]
  have M : (W p).price*(‖u‖+S)≤C*(S+E) := by
    calc
      _ ≤ J*((vC+1)*(S+E)) := mul_le_mul K uS (add_nonneg (norm_nonneg _) S₀.le) J₀
      _ = (J*(vC+1))*(S+E) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left vC₀.le) Splus
  have small : closedBall (A.chart p p) (r p)⊆closedBall (A.chart p p) (W p).jetRadius :=
    closedBall_subset_closedBall (rJ p)
  obtain ⟨_,U,V,D⟩ := localPrice p i.property
  refine ⟨?_,fun j=>?_,fun j k=>?_⟩
  · exact actualGraph_local_Holder_mono_domain _ _ small _ _ _
      (actualGraph_Holder_local_mono_constant _ _ _ _ M _ U)
  · exact actualGraph_local_Holder_mono_domain _ _ small _ _ _
      (actualGraph_Holder_local_mono_constant _ _ _ _ M _ (V j))
  · exact actualGraph_local_Holder_mono_domain _ _ small _ _ _
      (actualGraph_Holder_local_mono_constant _ _ _ _ M _ (D j k))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_finite_fixed_boxes_height_jets_and_ordered_radii