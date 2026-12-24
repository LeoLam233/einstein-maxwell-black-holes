import TOD4_GRAPH_APPENDIX_ACTUAL_SAME_NONDIVERGENCE
import TOD4_HORIZON_ACTUAL_RAW_LOWER_HOLDER_R4
import TOD4_SCHAUDER_ACTUAL_HESSIAN_FULL_TRACE_L2_R2

/-! The composed principal and scalar source on the
actual graph's C¹,α jet range are Hölder. This is the
quasilinear graph estimate, not an affine placeholder. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_Holder_smooth_outer_on_actual_jet
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Set SpaceModel) (K : Set X) (k : IsCompact K) (cv : Convex ℝ K)
    (J : SpaceModel→X) (f : X→ℝ) (fc : ∀ x∈K,ContDiffAt ℝ 1 f x)
    (α L : ℝ) (L₀ : 0≤L) (maps : MapsTo J U K)
    (JH : ∀ x∈U,∀ y∈U,‖J x-J y‖≤L*‖x-y‖^α) :
    ∃ C≥0,ActualGraphLocalScalarHolderBound U α C (f∘J) := by
  obtain ⟨B,hB,S,T⟩ := actualGraph_smooth_compact_C1_uniform_pair K k cv f fc
  let C := B*(1+L)
  have hC : 0≤C := mul_nonneg hB (add_nonneg zero_le_one L₀)
  refine ⟨C,hC,fun x hx=>(S _ (maps hx)).trans ?_,?_⟩
  · dsimp [C]
    nlinarith only [mul_nonneg hB L₀]
  · intro x hx y hy
    have h := (T _ (maps hx) _ (maps hy)).trans (mul_le_mul_of_nonneg_left (JH x hx y hy) hB)
    have c : B*L≤C := by dsimp [C]; nlinarith only [hB]
    exact h.trans (by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right c (Real.rpow_nonneg (norm_nonneg _) _))

theorem actualGraph_Holder_true_full_jet_from_same_scalar_slots
    (U : Set SpaceModel) (u : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ)
    (α C P : ℝ) (hα : 0<α) (hα₁ : α≤1) (C₀ : 0≤C) (P₀ : 0≤P)
    (diam : ∀ x∈U,∀ y∈U,‖x-y‖≤1)
    (uH : ActualGraphLocalScalarHolderBound U α C u)
    (vH : ∀ j,ActualGraphLocalScalarHolderBound U α P (v j))
    (read : ∀ x∈U,∀ j,fderiv ℝ u x (endUnitAxis j)=v j x) :
    ∀ x∈U,∀ y∈U,‖actualGraphFullJetDisplay u x-actualGraphFullJetDisplay u y‖≤
      (1+C+3*P)*‖x-y‖^α := by
  intro x hx y hy
  let a := WithLp.toLp 2 (fun i : Ix3=>v i x-v i y)
  have A : ‖a‖≤3*P*‖x-y‖^α := by
    conv_lhs => rw [←sum_smul_endUnitAxis a]
    refine (norm_sum_le _ _).trans ?_
    have axis (i : Ix3) : ‖endUnitAxis i‖=1 := by
      rw [endUnitAxis_basis]
      exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one i
    simp only [norm_smul,Real.norm_eq_abs,axis,mul_one]
    calc
      _ ≤ ∑ _ : Ix3,P*‖x-y‖^α := Finset.sum_le_sum (fun i _=>(vH i).2 x hx y hy)
      _ = _ := by simp; ring
  have J : (actualGraphFullJetDisplay u x-actualGraphFullJetDisplay u y).2.2=a := by
    apply PiLp.ext
    intro j
    change fderiv ℝ u x ((EuclideanSpace.basisFun Ix3 ℝ) j)-
      fderiv ℝ u y ((EuclideanSpace.basisFun Ix3 ℝ) j)=v j x-v j y
    rw [←endUnitAxis_basis,read x hx,read y hy]
  let B := (1+C+3*P)*‖x-y‖^α
  have d₀ : 0≤‖x-y‖^α := Real.rpow_nonneg (norm_nonneg _) _
  have d := actualGraph_norm_le_fractional_power_on_small_scale ‖x-y‖ α (norm_nonneg _) (diam x hx y hy) hα hα₁
  rw [Prod.norm_def,max_le_iff]
  refine ⟨d.trans ?_,?_⟩
  · nlinarith only [mul_nonneg C₀ d₀,mul_nonneg P₀ d₀]
  · rw [Prod.norm_def,max_le_iff,J]
    refine ⟨?_,A.trans ?_⟩
    · change ‖u x-u y‖≤B
      rw [Real.norm_eq_abs]
      refine ((uH.2 x hx y hy)).trans ?_
      dsimp only [B]
      nlinarith only [d₀,mul_nonneg P₀ d₀]
    · nlinarith only [d₀,mul_nonneg C₀ d₀]

set_option maxHeartbeats 1200000 in
theorem actualGraph_Holder_true_quasilinear_principal_and_source
    (U : Set SpaceModel) (K O : Set ActualGraphFullJet) (o : IsOpen O)
    (k : IsCompact K) (cv : Convex ℝ K) (s : K⊆O)
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (fC : ∀ i,ContDiffOn ℝ 2 (F i) O) (gC : ContDiffOn ℝ 1 G O)
    (J : SpaceModel→ActualGraphFullJet) (V : Ix3→SpaceModel→ℝ)
    (α L P : ℝ) (L₀ : 0≤L) (P₀ : 0≤P) (maps : MapsTo J U K)
    (JH : ∀ x∈U,∀ y∈U,‖J x-J y‖≤L*‖x-y‖^α)
    (vH : ∀ i,ActualGraphLocalScalarHolderBound U α P (V i)) :
    ∃ C≥0,
      (∀ i j,ActualGraphLocalScalarHolderBound U α C (fun x=>actualGraphJetLeadingMatrix F J x i j)) ∧
      ActualGraphLocalScalarHolderBound U α C (actualGraphJetNondivergenceSource F G J V) := by
  have D (i : Ix3) : ContDiffOn ℝ 1 (fderiv ℝ (F i)) O :=
    (fC i).fderiv_of_isOpen o (by norm_num)
  have price (i : Ix3) (r : ActualGraphFullJet) :=
    actualGraph_Holder_smooth_outer_on_actual_jet U K k cv J (fun q=>fderiv ℝ (F i) q r)
      (fun _ hx=>((D i).clm_apply contDiffOn_const).contDiffAt (o.mem_nhds (s hx))) α L L₀ maps JH
  have AA (i j : Ix3) := price i (0,0,endUnitAxis j)
  have X (i : Ix3) := price i (endUnitAxis i,0,0)
  have Z (i : Ix3) := price i (0,1,0)
  choose BA BA₀ BAH using AA
  choose BX BX₀ BXH using X
  choose BZ BZ₀ BZH using Z
  obtain ⟨Bg,Bg₀,BgH⟩ := actualGraph_Holder_smooth_outer_on_actual_jet U K k cv J G
    (fun _ hx=>gC.contDiffAt (o.mem_nhds (s hx))) α L L₀ maps JH
  let q := fun i=>BX i+2*P*BZ i
  let S := ∑ i : Ix3,q i
  let R := ∑ i : Ix3,∑ j : Ix3,BA i j
  let B := R+(Bg+S)
  have q₀ (i : Ix3) : 0≤q i := add_nonneg (BX₀ i) (mul_nonneg (mul_nonneg (by norm_num) P₀) (BZ₀ i))
  have S₀ : 0≤S := Finset.sum_nonneg (fun i _=>q₀ i)
  have R₀ : 0≤R := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>BA₀ i j))
  let term := fun i x=>fderiv ℝ (F i) (J x) (endUnitAxis i,0,0)+V i x*fderiv ℝ (F i) (J x) (0,1,0)
  have P (i : Ix3) : ActualGraphLocalScalarHolderBound U α (q i) (term i) :=
    actualGraph_Holder_local_add U α _ _ _ _ (BXH i)
      (actualGraph_local_scalar_Holder_product U α P (BZ i) P₀ (BZ₀ i) _ _ (vH i) (BZH i))
  have PH := actualGraph_Holder_local_scalar_sum U α (Finset.univ : Finset Ix3) q term (fun i _=>P i)
  have N := actualGraph_Holder_local_scalar_scaled U α S (-1) _ PH
  have N' : ActualGraphLocalScalarHolderBound U α S (fun x=> -(∑ i : Ix3,term i x)) := by
    simpa only [abs_neg,abs_one,one_mul,neg_one_mul] using N
  refine ⟨B,add_nonneg R₀ (add_nonneg Bg₀ S₀),?_,?_⟩
  · intro i j
    have e : BA i j≤R :=
      (Finset.single_le_sum (fun l _=>BA₀ i l) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun l _=>BA₀ k l)) (Finset.mem_univ i))
    exact actualGraph_Holder_local_mono_constant U α _ B (e.trans
      (le_add_of_nonneg_right (add_nonneg Bg₀ S₀))) _ (BAH i j)
  · have d := actualGraph_Holder_local_add U α Bg S _ _ BgH N'
    refine actualGraph_Holder_local_mono_constant U α _ B (le_add_of_nonneg_left R₀) _
      (actualGraph_Holder_local_congr U α _ _ _ d ?_)
    intro x _
    unfold actualGraphJetNondivergenceSource term
    rw [sub_eq_add_neg]
    rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_Holder_smooth_outer_on_actual_jet
#print axioms EMClassification.Tod4.actualGraph_Holder_true_full_jet_from_same_scalar_slots
#print axioms EMClassification.Tod4.actualGraph_Holder_true_quasilinear_principal_and_source
