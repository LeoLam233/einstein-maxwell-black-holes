import TOD4_TOD5_S1_ACTUAL_ONE_REAL_POSITIVE_FINITE_PRICE_CAP_COVERS_ALL_TRUE_DEFORMATION_ROOMS_R2
import TOD4_TOD5_S1_ACTUAL_THE_GENUINE_NATIVE_INWARD_AVERAGE_KEEPS_THE_MOVED_STRICT_CONORMAL_IN_THE_SAME_PHYSICAL_METRIC_R8
namespace EMClassification.Tod4
open Set Filter Function Topology Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 10000000 in
private theorem actualS1_full_true_dual_positive_margin_from_every_moved_unit_direction
    (G : (ℝ×SpaceModel)→L[ℝ](ℝ×SpaceModel)→L[ℝ]ℝ) (l : (ℝ×SpaceModel)→L[ℝ]ℝ)
    (m : ℝ) (unit : ∀ v : ℝ×SpaceModel,‖v‖=1→G v v≤0→G v (1,0)≤0→m≤l v) :
    ∀ v : ℝ×SpaceModel,G v v≤0→G v (1,0)<0→m*‖v‖≤l v := by
  intro v V F
  have v₀ : v≠0 := by
    intro E
    subst v
    simp only [map_zero,zero_apply,lt_self_iff_false] at F
  let r := ‖v‖
  have r₀ : 0<r := norm_pos_iff.mpr v₀
  let u := r⁻¹ • v
  have u₁ : ‖u‖=1 := by
    dsimp only [u]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr r₀),inv_mul_cancel₀ r₀.ne']
  have uC : G u u≤0 := by
    simp only [u,map_smul,_root_.smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr r₀.le)
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr r₀.le) V)
  have uF : G u (1,0)≤0 := by
    simp only [u,map_smul,_root_.smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr r₀.le) F.le
  have cost := unit u u₁ uC uF
  rw [show l u=r⁻¹*l v by simp only [u,map_smul,smul_eq_mul],←div_eq_inv_mul] at cost
  exact (le_div_iff₀ r₀).mp cost

set_option maxHeartbeats 16000000 in
/-- First freeze the actual finite receiving charts and take their
common compact bounds. The same a and ε then make the weak
height strictly spacelike almost everywhere against the true
moved cone in *all* these rooms, with the full homogeneous
margin used by the normalized inward average. -/
theorem actualS1_one_given_finite_family_of_true_old_rooms_gets_its_common_sinh_movement_and_ae_full_conormal_price
    {I : Type*} [Fintype I]
    (Y B : I→Set SpaceModel) (U : I→Set (ℝ×SpaceModel))
    (s : I→SpaceModel→ℝ) (τ : I→(ℝ×SpaceModel)→ℝ)
    (g : I→(ℝ×SpaceModel)→(ℝ×SpaceModel)→L[ℝ](ℝ×SpaceModel)→L[ℝ]ℝ)
    (C : I→NNReal) (c κ δ b t : I→ℝ)
    (c₀ : ∀ i,0<c i) (κ₀ : ∀ i,0<κ i) (δ₀ : ∀ i,0<δ i)
    (gL : ∀ i,LipschitzOnWith (C i) (g i) (U i))
    (buffer : ∀ i x,x∈Y i→∀ a,|a-s i x|≤δ i→(a,x)∈U i)
    (tt : ∀ i q,q∈U i→g i q (1,0) (1,0)≤0)
    (sym : ∀ i q,q∈U i→∀ v w,g i q v w=g i q w v)
    (cross : ∀ i q,q∈U i→∀ v : ℝ×SpaceModel,‖v‖=1→g i q v v≤0→g i q v (1,0)≤0→g i q v (1,0)≤ -(2*κ i))
    (clock : ∀ i x,x∈Y i→ DifferentiableAt ℝ (τ i) (s i x,x)∧|τ i (s i x,x)|≤t i∧
      |fderiv ℝ (τ i) (s i x,x) (1,0)|≤b i∧
      ∀ v : ℝ×SpaceModel,g i (s i x,x) v v≤0→g i (s i x,x) v (1,0)<0→
        c i*‖v‖≤fderiv ℝ (τ i) (s i x,x) v)
    (weak : ∀ i,∀ᵐ x ∂(volume : Measure SpaceModel).restrict (B i),
      x∈Y i ∧ DifferentiableAt ℝ (s i) x ∧
        ∀ v : ℝ×SpaceModel,g i (s i x,x) v v≤0→g i (s i x,x) v (1,0)<0→0≤v.1-fderiv ℝ (s i) x v.2) :
    ∃ a>0,∃ ε₀>0,∃ c'>0,∀ ε∈Ioo (0:ℝ) ε₀,∀ i,
      let h := WedgeEdge.originalTemporalHeightDeformation (s i) (τ i) a ε
      (∀ x∈Y i,|h x-s i x|≤δ i ∧ (h x,x)∈U i) ∧
      ∀ᵐ x ∂(volume : Measure SpaceModel).restrict (B i),
        x∈Y i ∧ DifferentiableAt ℝ h x ∧
        ∀ v : ℝ×SpaceModel,g i (h x,x) v v≤0→g i (h x,x) v (1,0)<0→
          (ε*a*c'/4)*‖v‖≤v.1-fderiv ℝ h x v.2 := by
  classical
  obtain ⟨m,m₀,M,M₀,cap⟩ := actualS1_finitely_many_actual_deformation_rooms_pay_one_positive_lower_and_one_finite_upper_price
    (Finset.univ : Finset I) c κ δ (fun i=>(C i:ℝ)) b t
    (fun i _=>c₀ i) (fun i _=>κ₀ i) (fun i _=>δ₀ i)
  have all (i : I) := cap i (Finset.mem_univ i)
  let C' : NNReal := ⟨M,M₀.le⟩
  have gL' (i : I) : LipschitzOnWith C' (g i) (U i) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x X y Y
    exact ((gL i).dist_le_mul x X y Y).trans
      (mul_le_mul_of_nonneg_right (all i).2.2.2.1 dist_nonneg)
  have clk (i : I) (x : SpaceModel) (X : x∈Y i) :
      DifferentiableAt ℝ (τ i) (s i x,x)∧|τ i (s i x,x)|≤M∧
      |fderiv ℝ (τ i) (s i x,x) (1,0)|≤M∧
      ∀ v : ℝ×SpaceModel,g i (s i x,x) v v≤0→g i (s i x,x) v (1,0)<0→
        m*‖v‖≤fderiv ℝ (τ i) (s i x,x) v := by
    have J := clock i x X
    exact ⟨J.1,J.2.1.trans (all i).2.2.2.2.2,J.2.2.1.trans (all i).2.2.2.2.1,
      fun v g f=>(mul_le_mul_of_nonneg_right (all i).1 (norm_nonneg _)).trans (J.2.2.2 v g f)⟩
  have edge (i : I) (p : ℝ×SpaceModel) (P : p∈U i) (v : ℝ×SpaceModel) (V : ‖v‖=1)
      (C₀ : g i p v v≤0) (N : g i p v (1,0)≤0) : g i p v (1,0)≤ -2*m := by
    have X := cross i p P v V C₀ N
    linarith only [X,(all i).2.1]
  obtain ⟨a,a₀,ε₀,pε,strictness⟩ :=
    actualS1_the_same_numeric_sinh_deformation_is_strict_on_an_entire_original_family_of_receiving_rooms
      Y U s τ g C' gL' m m m M M m₀ m₀ m₀ M₀.le M₀.le
      (fun i x X z Z=>buffer i x X z (Z.trans (all i).2.2.1)) tt sym edge clk
  refine ⟨a,a₀,ε₀,pε,m,m₀,?_⟩
  intro ε eps i h
  have law := strictness ε eps i
  have width (x : SpaceModel) (X : x∈Y i) : |h x-s i x|≤δ i :=
    (law.1 x X).trans (all i).2.2.1
  refine ⟨fun x X=>⟨width x X,buffer i x X _ (width x X)⟩,?_⟩
  filter_upwards [weak i] with x X
  obtain ⟨A,sd,Uold⟩ := X
  have zD : DifferentiableAt ℝ (fun y=>(s i y,y)) x := sd.prodMk differentiableAt_id
  let z (y : SpaceModel) := (s i y,y)
  have τD : DifferentiableAt ℝ (τ i) (z x) := (clock i x A).1
  have dτ : DifferentiableAt ℝ (fun y=>τ i (s i y,y)) x := by
    change DifferentiableAt ℝ ((τ i)∘z) x
    exact τD.comp x zD
  have H : DifferentiableAt ℝ h x := by
    unfold h WedgeEdge.originalTemporalHeightDeformation
    exact sd.sub ((differentiableAt_const _).mul ((Real.hasDerivAt_sinh _).differentiableAt.comp x
      ((differentiableAt_const _).mul dτ)))
  let l : (ℝ×SpaceModel)→L[ℝ]ℝ :=
    ContinuousLinearMap.fst ℝ ℝ SpaceModel-(fderiv ℝ h x).comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel)
  let m' := ε*a*m/4
  have unit : ∀ v : ℝ×SpaceModel,‖v‖=1→g i (h x,x) v v≤0→g i (h x,x) v (1,0)≤0→m'≤l v :=
    law.2 x A sd Uold
  exact ⟨A,H,actualS1_full_true_dual_positive_margin_from_every_moved_unit_direction (g i (h x,x)) l m' unit⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_one_given_finite_family_of_true_old_rooms_gets_its_common_sinh_movement_and_ae_full_conormal_price
