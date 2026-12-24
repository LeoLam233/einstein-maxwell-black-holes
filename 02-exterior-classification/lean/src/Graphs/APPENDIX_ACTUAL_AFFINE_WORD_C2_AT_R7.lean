import TOD4_GRAPH_APPENDIX_ACTUAL_TOP_WORD_HOLDER_R6
import TOD4_GRAPH_APPENDIX_ACTUAL_AFFINE_H2_MATERIAL_R4
import TOD4_GRAPH_APPENDIX_ACTUAL_JET_EXPRESSION_ROWS_R8
import TOD4_GRAPH_APPENDIX_ACTUAL_HOLDER_LOCAL_L2
import TOD4_SCHAUDER_ACTUAL_ORIGINAL_SOLUTION_C2_R3

/-! One exact original axis-word gains two derivatives.
The lower source is a smooth finite expression in the
true order-(n+1) jets just proved Hölder by the weak law. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open ActualGraphJetExpression
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

set_option maxHeartbeats 2250000 in
theorem actualGraph_true_affine_word_C2_at_center
    (z : SpaceModel) (d ell : ℝ) (hd : 0<d) (he : 0<ell)
    (rawA : Ix3→Ix3→SpaceModel×ℝ→ℝ) (rawC : Ix3→SpaceModel×ℝ→ℝ)
    (O K : Set (SpaceModel×ℝ)) (o : IsOpen O) (k : IsCompact K) (cv : Convex ℝ K) (ko : K⊆O)
    (aC : ∀ i j,ContDiffOn ℝ ∞ (rawA i j) O) (cC : ∀ i,ContDiffOn ℝ ∞ (rawC i) O)
    (u : SpaceModel→ℝ) (I : List Ix3)
    (uC : ContDiffOn ℝ ((I.length:WithTop ENat)+1) u (ball z (2*d)))
    (jO : MapsTo (fun x=>(x,u x)) (ball z (2*d)) O)
    (jK : MapsTo (fun x=>(x,u x)) (closedBall z d) K)
    (sym : ∀ x∈closedBall z d,∀ i j,rawA i j (x,u x)=rawA j i (x,u x))
    (E : ∀ x∈closedBall z d,∀ v : SpaceModel,ell*‖v‖^2≤
      ∑ i : Ix3,(∑ j : Ix3,rawA i j (x,u x)*v j)*v i)
    (weak : ∀ φ : SpaceModel→ℝ,SmoothLocalTest ⟨ball z (2*d),isOpen_ball⟩ φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>actualGraphOriginalAffineRow
        (fun x i j=>rawA i j (x,u x)) (fun i x=>rawC i (x,u x)) u i y) (fun _=>0) φ x)=0) :
    ContDiffAt ℝ 2 (actualGraphIteratedAxisDerivative I u) z := by
  let n := I.length
  let Ω : Opens SpaceModel := ⟨ball z (2*d),isOpen_ball⟩
  let A := fun x i j=>rawA i j (x,u x)
  let C := fun i x=>rawC i (x,u x)
  let J := fun x=>(x,u x)
  let U := actualGraphIteratedAxisDerivative I u
  let C' := actualGraphIteratedAffineLower A C u I
  let V := fun j=>actualGraphAxisDerivative j U
  let g := actualGraphAffineSlopeSource A C' V
  have jC : ContDiffOn ℝ ((n:WithTop ENat)+1) J Ω := contDiffOn_id.prodMk uC
  have a (i j : Ix3) : ContDiffOn ℝ ((n:WithTop ENat)+1) (fun y=>A y i j) Ω :=
    ((aC i j).of_le (by simp)).comp jC jO
  have c (i : Ix3) : ContDiffOn ℝ ((n:WithTop ENat)+1) (C i) Ω :=
    ((cC i).of_le (by simp)).comp jC jO
  have dU (x : SpaceModel) (hx : x∈Ω) : DifferentiableAt ℝ u x :=
    (((uC.of_le (show (1:WithTop ENat)≤(n:WithTop ENat)+1 from le_add_of_nonneg_left bot_le)).contDiffAt
      (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero)
  have D (H : List Ix3) (hH : H.length≤I.length) (x : SpaceModel) (hx : x∈Ω) :
      DifferentiableAt ℝ (actualGraphIteratedAxisDerivative H u) x := by
    have h : (H.length:WithTop ENat)≤(I.length:WithTop ENat) := by exact_mod_cast hH
    exact (((actualGraph_original_axis_word_regular Ω H u 1 (uC.of_le (add_le_add_left h 1))).contDiffAt
      (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero)
  obtain ⟨rH,rH₀,rHd,rH₁,α,B,α₀,α₁,B₀,H⟩ :=
    actualGraph_true_affine_common_top_Holder z d ell hd he A C u n a c uC E weak
  let C₁ : Ix3→SpaceModel→ℝ := C'
  have v₁ : ContDiffOn ℝ 1 U Ω := actualGraph_original_axis_word_regular Ω I u 1 uC
  have c₁ (i : Ix3) : ContDiffOn ℝ 1 (C₁ i) Ω :=
    actualGraph_original_affine_lower_regular Ω I A C u 1 a c uC i
  have wQ := actualGraph_original_affine_all_word_weak Ω I A C u a c uC weak
  have w (φ : SpaceModel→ℝ) (hφ : SmoothLocalTest ⟨ball z d,isOpen_ball⟩ φ) :
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>actualGraphOriginalAffineRow A C' U i y)
        (fun _=>0) φ x)=0 :=
    wQ φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans (ball_subset_ball (by linarith only [hd]))⟩
  obtain ⟨rW,rW₀,rWd,W,WL,uv,vW,eq⟩ := actualGraph_affine_true_local_H2_nonderiv z d ell hd he A C' U
    (fun i j=>(a i j).of_le (le_add_of_nonneg_left bot_le)) c₁ v₁ E w
  let r := min rH (rW/2)
  have r₀ : 0<r := lt_min rH₀ (half_pos rW₀)
  have rdr : r≤d := (min_le_left _ _).trans rHd
  have r₁ : r≤1/2 := (min_le_left _ _).trans rH₁
  have rrW : r<rW := (min_le_right _ _).trans_lt (half_lt_self rW₀)
  let Q := closedBall z r
  let Uo := actualGraphAffineBall z r
  let Wo := actualGraphAffineBall z rW
  have Qd : Q⊆closedBall z d := closedBall_subset_closedBall rdr
  have Q₀ : Q⊆Ω := closedBall_subset_ball (rdr.trans_lt (by linarith only [hd]))
  have HU (m : List Ix3) (hm : m.length≤n+1) :
      ActualGraphLocalScalarHolderBound Q α B (actualGraphIteratedAxisDerivative m u) :=
    actualGraph_local_Holder_mono_domain Q _ (closedBall_subset_closedBall (min_le_left _ _)) α B _ (H m hm)
  have u₁ : ContDiffOn ℝ 1 u Ω := uC.of_le (le_add_of_nonneg_left bot_le)
  obtain ⟨f,_,_,⟨L,Lc⟩,_,_,_,localEq⟩ :=
    actualGraph_C1_compact_extension_on_germ z d (2*d) hd (by linarith only [hd]) u u₁
  let D₀ := 1+(L:ℝ)
  have Dn : 0≤D₀ := add_nonneg zero_le_one L.coe_nonneg
  have jL (x : SpaceModel) (hx : x∈Q) (y : SpaceModel) (hy : y∈Q) :
      ‖J x-J y‖≤D₀*‖x-y‖ := by
    have e₁ := (localEq x (Qd hx)).self_of_nhds
    have e₂ := (localEq y (Qd hy)).self_of_nhds
    have h := Lc.dist_le_mul x y
    rw [e₁,e₂,Real.dist_eq,dist_eq_norm] at h
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs]
    constructor
    · change ‖x-y‖≤(1+(L:ℝ))*‖x-y‖
      nlinarith only [mul_nonneg L.coe_nonneg (norm_nonneg (x-y))]
    · exact h.trans (by dsimp only [D₀]; nlinarith only [norm_nonneg (x-y)])
  have jK' : MapsTo J Q K := fun _ h=>jK (Qd h)
  have diam := actualGraph_compact_ball_diameter_at_most_one z r r₁
  have HA (i j : Ix3) : ∃ C₀≥0,ActualGraphLocalScalarHolderBound Q α C₀ (fun x=>A x i j) :=
    actualGraph_Holder_coefficient_from_smooth_actual_range Q K k cv J (rawA i j)
      (fun x hx=>((aC i j).contDiffAt (o.mem_nhds (ko hx))).of_le (by simp))
      α D₀ α₀ α₁.le Dn jK' diam jL
  let F := actualAffineSourceExpression rawA rawC I
  obtain ⟨Bg,Bg₀,Gh⟩ := F.eval_local_Holder O K o k cv ko
    (actual_source_expression_isSmooth rawA rawC I O o aC cC) Q u α D₀ α₀ α₁.le Dn jK' diam jL
    (fun m hm=>⟨B,B₀,HU m (hm.trans (actual_source_expression_order rawA rawC I))⟩)
  have el : EqOn (F.eval u) g Ω :=
    actual_original_affine_nondivergence_source_expression rawA rawC O o aC cC Ω u jO I dU D
  have gH : ActualGraphLocalScalarHolderBound Q α Bg g :=
    actualGraph_Holder_local_congr Q α Bg _ _ Gh (fun _ hx=>el (Q₀ hx))
  choose BA BA₀ BAh using HA
  let P := ∑ i : Ix3,∑ j : Ix3,BA i j
  have P₀ : 0≤P := Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>BA₀ i j))
  let T := P+B+Bg
  have T₀ : 0≤T := by dsimp [T]; linarith only [P₀,B₀,Bg₀]
  have AH (i j : Ix3) : ActualGraphLocalScalarHolderBound Q α T (fun x=>A x i j) := by
    have h : BA i j≤P :=
      (Finset.single_le_sum (fun l _=>BA₀ i l) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun l _=>BA₀ k l)) (Finset.mem_univ i))
    exact actualGraph_Holder_local_mono_constant Q α _ T (by dsimp only [T]; linarith only [h,B₀,Bg₀]) _ (BAh i j)
  have UH : ActualGraphLocalScalarHolderBound Q α B U := HU I (Nat.le_succ _)
  have VH (j : Ix3) : ActualGraphLocalScalarHolderBound Q α B (V j) := HU (j::I) le_rfl
  have imU : MemLp U 2 ((volume : Measure SpaceModel).restrict (ball z r)) :=
    actualGraph_local_measured_L2_from_true_closedBall_bound z r B U (v₁.continuousOn.mono Q₀) UH.1
  have imV (j : Ix3) : MemLp (V j) 2 ((volume : Measure SpaceModel).restrict (ball z r)) :=
    actualGraph_local_measured_L2_from_true_closedBall_bound z r B (V j)
      ((actualGraph_axis_derivative_local_regular Ω Ω.isOpen j U 0 v₁).continuousOn.mono Q₀) (VH j).1
  have sub : (Uo : Set SpaceModel)⊆Wo := ball_subset_ball rrW.le
  have aeQ : ∀ᵐ x ∂(volume : Measure SpaceModel).restrict Uo,
      actualNewtonMatrixContraction A (fun y i j=>W i j y) x=g x :=
    (ae_restrict_iff' Uo.isOpen.measurableSet).mpr
      (((ae_restrict_iff' Wo.isOpen.measurableSet).mp eq).mono (fun _ hx hy=>hx (sub hy)))
  have epos (v : Tangent) (hv : v≠0) : 0<spinPhysicalQuadratic (A z) v := by
    let w : SpaceModel := WithLp.toLp 2 v
    have w₀ : w≠0 := fun e=>hv (congrArg WithLp.ofLp e)
    have R := (mul_pos he (sq_pos_of_pos (norm_pos_iff.mpr w₀))).trans_le (E z (mem_closedBall_self hd.le) w)
    convert R using 1
    unfold spinPhysicalQuadratic
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    change A z i j*v i*v j=A z i j*v j*v i
    ring
  exact actualGraph_original_weak_solution_is_C2_at z r α T r₀ α₀ α₁ T₀ U g V W A
    (fun x hx=>sym x (Qd (ball_subset_closedBall hx))) epos
    (actualGraph_Holder_local_mono_constant Q α B T (by dsimp only [T]; linarith only [P₀,Bg₀]) _ UH)
    (actualGraph_Holder_local_mono_constant Q α Bg T (by dsimp only [T]; linarith only [P₀,B₀]) _ gH)
    (fun i=>actualGraph_Holder_local_mono_constant Q α B T (by dsimp only [T]; linarith only [P₀,Bg₀]) _ (VH i))
    AH imU imV (fun i j=>(WL i j).mono_measure (Measure.restrict_mono sub le_rfl))
    (fun j φ hφ=>uv j φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans sub⟩)
    (fun i j φ hφ=>vW i j φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans sub⟩) aeQ

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_true_affine_word_C2_at_center